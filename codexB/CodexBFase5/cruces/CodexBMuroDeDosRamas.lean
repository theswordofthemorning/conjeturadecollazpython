import CodexBLecturaLocalDeRamas

/- Codex B · La lectura modular de dos ramas separadas nunca fuerza
   una respuesta. Las citas exactas entre ramas son datos adicionales. -/
namespace CodexBMuroDeDosRamas
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBLecturaLocalDeRamas (paso Lee conserva)
open CodexBCartografia
open CodexBDosRespuestasSiempre (Respuesta residuos)
open CodexBIgualdadDeFilas (mismaFila)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {a b x m n w : ℕ}
set_option maxHeartbeats 1250000

theorem libre (s : 0<m) (d : ℕ) : 0<paso m d := by
  unfold paso CodexBTablaDeUnaSalida.modulo
  positivity

theorem aplica (p : viajero a) (d : ℕ) (l : a<x) (e : x ≡ a [MOD paso m d]) :
    Lee m d a x := by
  obtain ⟨k,f⟩ := (Nat.modEq_iff_dvd' l.le).mp e.symm
  rw [show x=a+paso m d*k by omega]
  exact conserva p m d k

theorem cualquier (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (l : viajero w) (u : Coordenadas) (D : Prop) (d e B : ℕ) :
    ∃ x>B, ∃ y>B, Lee m d a x ∧ Lee n e b y ∧ Respuesta w u D x y := by
  obtain ⟨x,h,y,k,r,f,g⟩ := residuos p q (libre s d) (libre t e) l u D (B+a+b)
  exact ⟨x,by omega,y,by omega,aplica p d (by omega) r,aplica q e (by omega) f,g⟩

theorem ambas (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (D : Prop) (d e B : ℕ) :
    ∃ x>B, ∃ y>B, Lee m d a x ∧ Lee n e b y ∧ viajero x ∧ viajero y ∧
      Identicos x 1 ∧ Identicos y 1 ∧ (mismaFila x y ↔ D) := by
  obtain ⟨x,h,y,k,r,f,g⟩ := CodexBDosRespuestasSiempre.filas p q
    (libre s d) (libre t e) D (B+a+b)
  exact ⟨x,by omega,y,by omega,aplica p d (by omega) r,aplica q e (by omega) f,g⟩

theorem invierte (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (d e B : ℕ) :
    ∃ x>B, ∃ y>B, Lee m d a x ∧ Lee n e b y ∧ viajero x ∧ viajero y ∧
      Identicos x 1 ∧ Identicos y 1 ∧ (mismaFila x y ↔ ¬mismaFila a b) :=
  ambas p q s t _ d e B

end CodexBMuroDeDosRamas
#print axioms CodexBMuroDeDosRamas.libre
#print axioms CodexBMuroDeDosRamas.aplica
#print axioms CodexBMuroDeDosRamas.cualquier
#print axioms CodexBMuroDeDosRamas.ambas
#print axioms CodexBMuroDeDosRamas.invierte
