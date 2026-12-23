import CodexBCincoPorCuatro

/- Codex B · Los cuatro enlaces con restos 2,8,2,8,2 permiten
   36 lecturas distintas del par de relojes. Todas se realizan
   con la última letra A, y en enteros positivos. -/
namespace CodexBTreintaYSeisDibujos
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas (U largo impares)
open CodexBAlfabetoCompleto (Lee Admisible existe)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBRetornoDeLetras (datos sitio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y : ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def desdeDos (k : ℕ) : Letra :=
  if k%3=0 then .A else if k%3=1 then .B else .C

def desdeOcho (k : ℕ) : Letra := if k%2=0 then .D else .E

def plan (a : Fin 36) : ℕ → Letra
  | 0 => desdeDos a.val
  | 1 => desdeOcho (a.val/3)
  | 2 => desdeDos (a.val/6)
  | 3 => desdeOcho (a.val/18)
  | _ => .A

theorem matriz : ∀ a : Fin 36,
    (∀ k : Fin 4, admite (plan a k.val) (plan a (k.val+1))) ∧
    (∀ k : Fin 5, tipo (plan a k.val)=(if k.val%2=0 then 2 else 8)) := by
  decide +kernel

theorem distintos : ∀ a b : Fin 36, plan a 0=plan b 0 → plan a 1=plan b 1 →
    plan a 2=plan b 2 → plan a 3=plan b 3 → a=b := by
  decide +kernel

theorem construye (a : Fin 36) : ∃ x, Sitio x ∧ Lee (plan a) 4 x :=
  (existe _ _).mp (fun i l=>(matriz a).1 ⟨i,l⟩)

theorem tiempos : ∀ f g : Fila, tipo (tabla f).letra=tipo (tabla g).letra →
    (tabla f).fin=(tabla g).fin → (tabla f).pasos=(tabla g).pasos →
    (tabla f).unos=(tabla g).unos → f=g := by decide +kernel

theorem letra (p : Sitio x) (q : Sitio y) (u : x%9=y%9) (v : U x%9=U y%9)
    (a : largo x=largo y) (b : impares x = impares y) : lee x=lee y := by
  have t := tiempos (fila x) (fila y)
    (by rw [(datos p).1,(datos q).1,de_sitio p,de_sitio q,u])
    (by rw [(datos p).2,(datos q).2,de_sitio (sitio p),de_sitio (sitio q),v]) a b
  rw [←(datos p).1,←(datos q).1,t]

theorem alterna (p : Sitio x) (a : Fin 36) (t : Lee (plan a) 4 x) (i : ℕ) (l : i≤4) :
    (U^[i] x)%9=(if i%2=0 then 2 else 8) := by
  rw [←de_sitio (mantiene p i),t _ l]
  exact (matriz a).2 ⟨i,by omega⟩

end CodexBTreintaYSeisDibujos
#print axioms CodexBTreintaYSeisDibujos.matriz
#print axioms CodexBTreintaYSeisDibujos.distintos
#print axioms CodexBTreintaYSeisDibujos.construye
#print axioms CodexBTreintaYSeisDibujos.tiempos
#print axioms CodexBTreintaYSeisDibujos.letra
#print axioms CodexBTreintaYSeisDibujos.alterna
