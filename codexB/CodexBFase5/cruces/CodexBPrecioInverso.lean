import CodexBRigidezPadres

/- Codex B · Al invertir hasta un destino z con w impares disponibles,
   se acotan a la vez el primer término y la pendiente de TODOS los
   orígenes. Dos cotas permiten detener la búsqueda. -/
namespace CodexBPrecioInverso
open Salidas Reinicios CodexBTrazo
variable {x y z w k p d a m j : ℕ}

theorem paso (x : ℕ) : 2^(x%2)*(T x+1)≤3^(x%2)*(x+1) := by
  rcases Nat.mod_two_eq_zero_or_one x with t|t <;> rw [t] <;> unfold T <;>
    split <;> norm_num <;> omega

theorem recorre (d x : ℕ) :
    2^peso d x*(iterar d x+1)≤3^peso d x*(x+1) := by
  induction d generalizing x with
  | zero => simp [peso,iterar]
  | succ d ih =>
    rw [peso,iterar,pow_add,pow_add,mul_assoc]
    calc
      _ ≤ 2^(x%2)*(3^peso d (T x)*(T x+1)) := Nat.mul_le_mul_left _ (ih _)
      _ = 3^peso d (T x)*(2^(x%2)*(T x+1)) := by ring
      _ ≤ 3^peso d (T x)*(3^(x%2)*(x+1)) := Nat.mul_le_mul_left _ (paso x)
      _ = _ := by ring

theorem primer (g : iterar d x=z) (l : peso d x≤w) :
    2^w*(z+1)≤3^w*(x+1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [←g,pow_add,pow_add,mul_comm _ (2^q),mul_comm _ (3^q),mul_assoc,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (recorre d x)

theorem segundo (l : peso d x≤w) (j : ℕ) :
    2^(j+w) ≤ 2^(j+d)*3^(w-peso d x) := calc
  _ ≤ 2^(j+d+(w-peso d x)) := Nat.pow_le_pow_right (by decide) (by
    have := cota d x
    omega)
  _ ≤ _ := by rw [pow_add 2 (j+d)];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

def Corta (m a j w z : ℕ) :=
  a≤2^(j+w) ∧ 3^w*(m+1) ≤ 2^w*(z+1)
instance (m a j w z : ℕ) : Decidable (Corta m a j w z) := by unfold Corta;infer_instance

def Domina (m a j w z : ℕ) := ∀ d x, iterar d x=z → peso d x≤w →
  m≤x ∧ a≤2^(j+d)*3^(w-peso d x)

theorem corta (h : Corta m a j w z) : Domina m a j w z := by
  intro d x g l
  have t := le_of_mul_le_mul_left (h.2.trans (primer g l)) (by positivity : 0<3^w)
  exact ⟨by omega,h.1.trans (segundo l j)⟩

theorem par {n : ℕ} (g : iterar (n+1) x=z) (e : iterar n x%2=0) :
    iterar n x=2*z ∧ peso (n+1) x=peso n x := by
  rw [CodexBVisita.paso,T,ite_eq_left e] at g
  rw [CodexBImparesDistintos.peso_uno,e]
  omega

theorem impar {n : ℕ} (g : iterar (n+1) x=z) (e : iterar n x%2=1) :
    z%3=2 ∧ iterar n x=(2*z-1)/3 ∧ peso (n+1) x=peso n x+1 := by
  rw [CodexBVisita.paso,T,ite_eq_right (by omega)] at g
  rw [CodexBImparesDistintos.peso_uno,e]
  omega

theorem abre (h : m≤z ∧ a≤2^j*3^w)
    (f : Domina m a (j+1) w (2*z))
    (t : 0<w → z%3=2 → Domina m a (j+1) (w-1) ((2*z-1)/3)) :
    Domina m a j w z := by
  rintro (_|n) x g l
  · change x=z at g
    simpa [g,peso] using (show m≤z ∧ a≤2^(j+0)*3^(w-peso 0 z) by simpa [peso] using h)
  rw [show j+n.succ=j+1+n by omega]
  rcases Nat.mod_two_eq_zero_or_one (iterar n x) with e|e
  · obtain ⟨u,v⟩ := par g e
    rw [v] at l ⊢
    exact f n x u l
  obtain ⟨s,u,v⟩ := impar g e
  rw [v] at l ⊢
  rw [show w-(peso n x+1)=w-1-peso n x by omega]
  exact t (by omega) s n x u (by omega)

end CodexBPrecioInverso
#print axioms CodexBPrecioInverso.recorre
#print axioms CodexBPrecioInverso.primer
#print axioms CodexBPrecioInverso.segundo
#print axioms CodexBPrecioInverso.corta
#print axioms CodexBPrecioInverso.abre
