/- La mayor razón entre pico ordinario más uno y techo mínimo
   más uno es 9/2. Parte superior, sin asumir llegada a 1. -/
import ConexionMarca
namespace PicoOrdinario
open Salidas VecinasPrefijo TerminalesHuella TechoTerminal ConexionMarca PrimeraMarca

def Cota (M y : Nat) :=
  2*(y+1)≤9*(M+1) ∧ (y%4=2 → 2*(2*y+1)≤9*(M+1))

variable {M x a b c y j : Nat}

theorem dos (h : Limpio M y) (d : y%9=8) (e : y%4=2) : Cota M y := by
  have w : 24*(y/36)+17≤M := Nat.le_of_not_lt fun z =>
    h (y/36) (formas.mpr ⟨z,Or.inl (by omega)⟩)
  unfold Cota
  omega

theorem tres (h : Limpio M y) (d : y%27=26) (e : y%4=0) : Cota M y := by
  have w : 24*(y/108)+17≤M := Nat.le_of_not_lt fun z =>
    h (y/108) (formas.mpr ⟨z,Or.inr (by omega)⟩)
  unfold Cota
  omega

theorem parHasta {L : Nat} (g : x≤M) (p : ∀ j, j≤L → Limpio M (iterar j x))
    (i : Nat) (u : i≤L) (e : iterar i x%2=0) :
    Cota M (iterar i x) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := p i u
    cases i with
    | zero => change Cota M x; unfold Cota; omega
    | succ i =>
      have q (l : Nat) : iterar (l+1) x=T (iterar l x) := by rw [sumar]; rfl
      have v := q i
      unfold T at v
      split at v
      · have w := ih i (by omega) (by omega) (by assumption)
        unfold Cota at *
        omega
      next o =>
        cases i with
        | zero =>
          change x%2≠0 at o
          change iterar (0+1) x=(3*x+1)/2 at v
          unfold Cota
          omega
        | succ i =>
          have w := q i
          unfold T at w
          split at w
          · have b := ih i (by omega) (by omega) (by assumption)
            unfold Cota at *
            omega
          next u =>
            by_cases a : iterar (i+1+1) x%4=2
            · exact dos h (by omega) a
            cases i with
            | zero =>
              change x%2≠0 at u
              change iterar (0+1) x=(3*x+1)/2 at w
              unfold Cota
              omega
            | succ i =>
              have t := q i
              unfold T at t
              split at t
              · have b := ih i (by omega) (by omega) (by assumption)
                unfold Cota at *
                omega
              exact tres h (by omega) (by omega)

theorem par (g : x≤M) (p : Cabe M x) (i : Nat) (e : iterar i x%2=0) :
    Cota M (iterar i x) :=
  parHasta (L:=i) g (fun j _ k t => Nat.not_lt_of_ge (p j k (by rw [sumar]; exact t.2)) t.1)
    i (Nat.le_refl _) e

theorem tope (g : x≤M) (p : Cabe M x) (j : Nat) :
    2*(iterar j x+1)≤9*(M+1) := by
  obtain ⟨F,⟨r,t,v,_,w⟩,o⟩ := existe (iterar j x)
  have a := Triangulo.racha _ _ _ v
  have h : iterar (j+r) x+1=F := by rw [sumar,a,w]
  have b : iterar j x+1≤F := by
    rw [v,w]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have := (par g p (j+r) (by omega)).1
  omega

theorem techo (r : Red M x 1) (j : Nat) : 2*(iterar j x+1)≤9*(M+1) := by
  have a := MinimosTecho.limites r
  exact tope a.2.1 ((uno a.1 a.2.1).mp r).2 j

end PicoOrdinario
#print axioms PicoOrdinario.par
#print axioms PicoOrdinario.tope
#print axioms PicoOrdinario.techo
