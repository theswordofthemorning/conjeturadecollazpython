import CodexBAvocetasUnSaltoPorSentido

/- Codex B · R698 · Avocetas. Fuera de los ciclos, la primera fecha de una reunión crece con la copia sólo después de una posible meseta. -/
namespace CodexBAvocetasMeseta
open Salidas (iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCorte (Primero Separados)
open CodexBAvocetasPlazoDeCualquierCopia
open CodexBAvocetasUnSaltoPorSentido (fecha inversa)
attribute [local irreducible] Salidas.T Salidas.iterar

def NoVuelve (x : ℕ) := ∀ t>0, iterar t x≠x
def Esquina (H x y h : ℕ) :=
  h=H ∨ (∃ k, Salto H x y h k) ∨ (∃ k, Salto H y x h k)

variable {H x y h k q r : ℕ}

theorem termina (u : NoVuelve x) (p : Primero H x y) (f : Salto H x y h k) : h+k=H := by
  have l := fecha p f
  obtain ⟨i,b,j,t,g⟩ := p.1
  by_contra! a
  apply u (i+(h+k-j)) (by omega)
  rw [sumar,g,←sumar,Nat.add_sub_of_le (by omega : j≤h+k),sumar,f.2.2,
      (CodexBDelCocienteAUnaFilaDeViajeros.dobles ..).1]

theorem alcanza_minimo (u : NoVuelve x) (v : NoVuelve y) (p : Primero H x y)
    (b : Esquina H x y h) (t : max H (r+h)≤q) :
    Cita q (2^r*x) (2^r*y) := by
  rw [regla p]
  rcases b with e|⟨k,g⟩|⟨k,g⟩
  · exact Or.inr (Or.inl (by omega))
  · have z := termina u p g
    exact Or.inr (Or.inr (Or.inl ⟨h,k,g,by omega⟩))
  have z := termina v (inversa p) g
  exact Or.inr (Or.inr (Or.inr ⟨h,k,g,by omega⟩))

theorem formula (u : NoVuelve x) (v : NoVuelve y) (s : Separados x y) (p : Primero H x y) :
    ∃ h≤H, ∀ r q, Cita q (2^r*x) (2^r*y) ↔ max H (r+h)≤q := by
  classical
  have a : ∃ h, Esquina H x y h := ⟨H,Or.inl rfl⟩
  have b : Esquina H x y H := Or.inl rfl
  refine ⟨Nat.find a,Nat.find_min' a b,fun r q=>⟨fun t=>?_,
    alcanza_minimo u v p (Nat.find_spec a)⟩⟩
  have z : H≤q := le_of_not_gt (fun e=>p.2 q e (proyecta t))
  have m := Nat.find_min' a b
  rcases (regla p r q).mp t with ⟨k,_,g|g⟩|g|⟨i,k,d,l⟩|⟨i,k,d,l⟩
  · exact False.elim ((s k).1 g)
  · exact False.elim ((s k).2 g)
  · omega
  · have w := Nat.find_min' a (show Esquina H x y i from Or.inr (Or.inl ⟨k,d⟩))
    omega
  have w := Nat.find_min' a (show Esquina H x y i from Or.inr (Or.inr ⟨k,d⟩))
  omega

end CodexBAvocetasMeseta
#print axioms CodexBAvocetasMeseta.termina
#print axioms CodexBAvocetasMeseta.alcanza_minimo
#print axioms CodexBAvocetasMeseta.formula
