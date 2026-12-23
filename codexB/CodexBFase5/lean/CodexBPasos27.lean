import CodexBAristaRecta

/- Codex B · Cada recta r z h k representa z + 2^h 3^k t.
   En una línea se verifican la cima propia, la llegada de alguien
   menor y el mínimo de la otra rama con reloj libre. -/
namespace CodexBPasos27
open CodexBFila CodexBCima CodexBRectas CodexBBarrera27 CodexBAristaRecta
open CodexBRecorrido CodexBTechoFisico

def nombre : ℕ → Recta
  | 0 => inicio
  | 1 => r 31 56 19
  | 2 => r 91 48 25
  | 3 => r 103 45 27
  | 4 => r 175 41 30
  | 5 => r 111 34 34
  | 6 => r 283 29 38
  | 7 => r 319 26 40
  | 8 => r 159 25 40
  | 9 => r 607 19 45
  | _ => inicio

def altura : ℕ → Recta
  | 0 => r 62 57 19
  | 1 => r 242 51 24
  | 2 => r 206 46 27
  | 3 => r 350 42 30
  | 4 => r 890 37 34
  | 5 => r 566 30 38
  | 6 => r 638 27 40
  | 7 => r 3644 20 46
  | 8 => r 1214 20 45
  | _ => cumbre

def Prueba (i t : ℕ) :=
  Admite (valor (nombre i) t) ∧ cima (valor (nombre i) t)=valor (altura i) t ∧
  L (valor (nombre i) t)=valor (nombre (i+1)) t

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem ult (t : ℕ) : Prueba 9 t := by
  have p := CodexBRectas.admite (x:=nombre 9) (by decide +kernel) t
  have q := pico (x:=nombre 9) (y:=cumbre) (n:=5) (by decide +kernel) t
  have e := anterior (x:=cumbre) (by decide) t
  exact ⟨p,q,unico_por_altura (retiro p (q.trans e)) (CodexBRetiro27.pierde t)⟩

theorem pasos (t : ℕ) (i : ℕ) (l : i<10) : Prueba i t := by
  interval_cases i
  · exact certifica (X:=nombre 0) (H:=altura 0) (A:=inicio) (Y:=nombre 1) (S:=r 71 54 21)
      (j:=2) (k:=2) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  · exact certifica (X:=nombre 1) (H:=altura 1) (A:=inicio) (Y:=nombre 2) (S:=r 350 42 30)
      (j:=5) (k:=8) (m:=9) (n:=6) (d:=9) (by decide +kernel) t
  · exact certifica (X:=nombre 2) (H:=altura 2) (A:=nombre 2) (Y:=nombre 3) (S:=r 233 43 29)
      (j:=2) (k:=2) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  · exact certifica (X:=nombre 3) (H:=altura 3) (A:=inicio) (Y:=nombre 4) (S:=r 395 39 32)
      (j:=3) (k:=17) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  · exact certifica (X:=nombre 4) (H:=altura 4) (A:=inicio) (Y:=nombre 5) (S:=r 1079 23 43)
      (j:=4) (k:=22) (m:=14) (n:=11) (d:=15) (by decide +kernel) t
  · exact certifica (X:=nombre 5) (H:=altura 5) (A:=nombre 5) (Y:=nombre 6) (S:=r 638 27 40)
      (j:=4) (k:=4) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  · exact certifica (X:=nombre 6) (H:=altura 6) (A:=nombre 5) (Y:=nombre 7) (S:=r 719 24 42)
      (j:=2) (k:=7) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  · exact certifica (X:=nombre 7) (H:=altura 7) (A:=inicio) (Y:=nombre 8) (S:=cumbre)
      (j:=6) (k:=39) (m:=6) (n:=11) (d:=18) (by decide +kernel) t
  · exact certifica (X:=nombre 8) (H:=altura 8) (A:=nombre 8) (Y:=nombre 9) (S:=r 1367 17 47)
      (j:=5) (k:=5) (m:=3) (n:=2) (d:=3) (by decide +kernel) t
  exact ult t

end CodexBPasos27

#print axioms CodexBPasos27.pasos
