/- Una diferencia de color en la fila original se transporta a la de lazos.
   Los dos colores distinguen una clase de encuentro fijada de antemano. -/
import SemillasLazo
namespace PuenteLazo
open Ramas PasosLazo BandaLazo SemillasLazo VecinasLazo Copa

def Consultas (C : Nat → Prop) (a : Nat) :=
  ∀ u, u%24=19 → 3*a≤u → u≤1157*a → Iguales C u

def Lleva (a b : Nat) :=
  ∀ (C : Nat → Prop) (v M : Nat), Respeta C M → 6942*(a*v+b)≤M →
    Consultas C (a*v+b) → Iguales C (a*v+b)

theorem hoja {a b : Nat} {qs : List Afin}
    (e : valido (filtro a b) (a,b) (2*a,2*b) qs=true)
    (d : ((a,b)::(2*a,2*b)::qs).all (Dentro 6942 (a,b))=true) : Lleva a b := by
  intro C v M hc tope t
  have h : Vale (filtro a b) C v := by
    intro p _ g
    simp only [filtro,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨r,i⟩,j⟩,k⟩,l⟩ := g
    have ii := Nat.mul_le_mul_right v i
    have kk := Nat.mul_le_mul_right v k
    rw [Nat.mul_assoc] at ii kk
    exact t _ (resto r v) (by unfold valor; omega) (by unfold valor; omega)
  simpa only [valor,Nat.mul_assoc,Nat.mul_add,Iguales] using
    camino hc h e (origen:=(a,b)) (k:=6942) tope d

theorem dividir {a b : Nat} (l : Lleva (2*a) b) (r : Lleva (2*a) (b+a)) : Lleva a b := by
  intro C v M hc tope t
  rcases ramas_paridad a b v with e|e <;> rw [e] at tope t ⊢
  · exact l C _ M hc tope t
  · exact r C _ M hc tope t

set_option maxHeartbeats 2000000 in
theorem lleva : Lleva 12 11 :=
  dividir (dividir
    (dividir (hoja camino96_11 (by decide +kernel)) (hoja camino96_59 (by decide +kernel)))
    (dividir (hoja camino96_35 (by decide +kernel)) (hoja camino96_83 (by decide +kernel))))
    (dividir (hoja camino48_23 (by decide +kernel)) (hoja camino48_47 (by decide +kernel)))

theorem trasladar {a M : Nat} {C : Nat → Prop} (r : a%12=11)
    (hc : Respeta C M) (h : 6942*a≤M) (d : ¬Iguales C a) :
    ∃ q, q%24=19 ∧ 3*a≤q ∧ q≤1157*a ∧ ¬Iguales C q := by
  apply Classical.byContradiction
  intro e
  have c : Consultas C a := fun q f l u =>
    Classical.byContradiction fun g => e ⟨q,f,l,u,g⟩
  apply d
  have eq : 12*(a/12)+11=a := by omega
  have t := lleva C (a/12) M hc
  rw [eq] at t
  exact t h c

theorem frontera {a x : Nat} (r : a%12=11)
    (h : ¬(Junta x (4*a-2) ↔ Junta x (4*a-1))) :
    ∃ q, q%24=19 ∧ 3*a≤q ∧ q≤1157*a ∧ LazoFuente.Datos q ∧
      ¬(Junta x (4*q-2) ↔ Junta x (4*q-1)) := by
  obtain ⟨q,g,l,u,d⟩ := trasladar r (constante x _) (Nat.le_refl _)
    (fun e => h ((borde (by omega) _).mp e))
  exact ⟨q,g,l,u,LazoFuente.localiza (Or.inr (Or.inr g)),
    fun p => d ((borde (by omega) _).mpr p)⟩

#print axioms lleva
#print axioms trasladar
#print axioms frontera
end PuenteLazo
