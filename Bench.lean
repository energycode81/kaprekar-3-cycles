import KCore.Defs
open PL

def runOne (eps : Int) (s t : Nat) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r := checkLabel eps s t
  IO.println s!"checkLabel eps={eps} s={s} t={t} : {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"  time {t1 - t0} ms"
  (← IO.getStdout).flush
  return r

def main (args : List String) : IO Unit := do
  match args with
  | ["step"] =>
    -- 86526432 -> 64308654 -> 83208762 -> 86526432 as digit counts
    let v := [0, 0, 2, 1, 1, 1, 2, 0, 1, 0, 4, 1]
    IO.println s!"{stepV v}\n{stepV (stepV v)}\n{stepV (stepV (stepV v))}"
  | ["all"] =>
    let t0 ← IO.monoMsNow
    let mut labels : List (Int × Nat × Nat) := []
    for e in [0, 1] do
      for s in [1:10] do
        for t in [s:10] do
          labels := (e, s, t) :: labels
    let tasks := labels.map fun (e, s, t) =>
      ((e, s, t), Task.spawn (prio := .dedicated) fun _ => checkLabel e s t)
    let mut ok := true
    for ((e, s, t), task) in tasks do
      let r := task.get
      IO.println s!"eps={e} s={s} t={t} : {r}"
      (← IO.getStdout).flush
      ok := ok && r
    let t1 ← IO.monoMsNow
    IO.println s!"ALL 90 LABELS: {ok}   ({t1 - t0} ms)"
  | [e, s, t] => discard <| runOne e.toInt! s.toNat! t.toNat!
  | [e] =>
    let mut ok := true
    for s in [1:10] do
      for t in [s:10] do
        let r ← runOne e.toInt! s t
        ok := ok && r
    IO.println s!"ALL eps={e}: {ok}"
  | _ => IO.println "usage: bench step | bench eps s t | bench eps"
