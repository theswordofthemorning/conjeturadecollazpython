import CodexBCruce

/- Codex B · El viajero que paga una pérdida es el mismo en todos los
   plazos. El precio propio del reloj largo no se vuelve a minimizar. -/
namespace CodexBPerdidas
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo
open CodexBTransporteInverso CodexBMaximo CodexBCruce IgualdadIdentitaria
variable {x y z d q : ℕ}

def Cuenta (d x : ℕ) : ℚ := (2:ℚ)*minimo d (Dest d x) / bruto (d+1) x
def Perdio (d x : ℕ) : Prop := Cuenta (d+1) x<Cuenta d x
def Pendiente (q d x : ℕ) : Prop := 3≤Dest d x ∧ Umbral q < Cuenta d x

theorem impar (h : x%2=1) (d : ℕ) : Cuenta d x ≠ 1 := by
  have a : 0<x := by omega
  have b : 0<bruto (d+1) x := by unfold bruto;positivity
  intro g
  unfold Cuenta at g
  rw [div_eq_iff (by positivity),one_mul] at g
  have e : 2*minimo d (Dest d x)=bruto (d+1) x := by exact_mod_cast g
  have t := CodexBCapas.paridad (d+1) x
  omega

theorem inicio (o : x%2=1) : Cuenta 0 x=Umbral (3*x) := by
  have h := primer x
  rw [o,pow_one] at h
  unfold Cuenta Umbral Dest
  rw [PrecioInverso.minimo,iterar,iterar,bruto,peso,peso,o,add_zero,pow_one,←Nat.cast_ofNat (n:=2),
      ←Nat.cast_mul,←h,Nat.cast_add,Nat.cast_one]

theorem producto (hx : 0<x) (d : ℕ) :
    Cuenta (d+1) x * Rama d (Dest d x) =
      Cuenta d x * minimo (d+1) (T (Dest d x)) := by
  have g : bruto (d+2) x=3^(Dest d x%2)*bruto (d+1) x := final _ _
  have p : 0<bruto (d+1) x := by unfold bruto;positivity
  unfold Cuenta Rama
  rw [avanza_dest,g,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem baja (hx : 0<x) (d : ℕ) : Cuenta (d+1) x ≤ Cuenta d x := by
  have t : 0<Dest d x := BasesPadres.positivo _ x hx
  have p := positivo d t
  have n : 0 < (Rama d (Dest d x):ℚ) := by unfold Rama;positivity
  apply le_of_mul_le_mul_right _ n
  rw [producto hx]
  have h : (minimo (d+1) (T (Dest d x)):ℚ) ≤ Rama d (Dest d x) := by
    exact_mod_cast PrecioInverso.paso d (Dest d x)
  exact mul_le_mul_of_nonneg_left h (by unfold Cuenta; positivity)

theorem pierde_iff (hx : 0<x) (d : ℕ) :
    Perdio d x ↔ ∃ z, Rival d (Dest d x) z := by
  have p := positivo d (show 0<Dest d x from BasesPadres.positivo _ x hx)
  have k : 0<bruto (d+1) x := by unfold bruto;positivity
  have n : 0 < (Rama d (Dest d x):ℚ) := by unfold Rama;positivity
  have v : 0 < Cuenta d x := by unfold Cuenta;positivity
  unfold Perdio
  rw [hay_otra,←mul_lt_mul_iff_left₀ n,producto hx,mul_lt_mul_iff_right₀ v]
  exact_mod_cast Iff.rfl

theorem ultima (hx : 0<x) :
    ∃ D, ∀ d≥D, Cuenta d x=Cuenta D x ∧ ¬∃ z, Rival d (Dest d x) z := by
  obtain ⟨D,f⟩ := paso_fijo (show 0<T x from BasesPadres.positivo 1 x hx)
  have t (d : ℕ) (hd : d≥D) : ¬∃ z, Rival d (Dest d x) z := by
    rw [hay_otra]
    have a : minimo (d+1) (Dest (d+1) x)=Rama d (Dest d x) := f d hd
    rw [←avanza_dest,a]
    exact lt_irrefl _
  refine ⟨D,?_⟩
  intro d hd
  refine ⟨?_,t d hd⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←add_assoc]
    have v : ¬Perdio (D+i) x := mt (pierde_iff hx _).mp (t _ (by omega))
    exact (le_antisymm (baja hx _) (le_of_not_gt v)).trans ih

theorem continua (hx : 0<x) (h : Pendiente q (d+1) x) : Pendiente q d x := by
  have t := h.1
  rw [avanza_dest] at t
  exact ⟨previo t,h.2.trans_le (baja hx _)⟩

theorem deja (hx : 0<x) (h : Pendiente q d x) (g : ¬Pendiente q (d+1) x) :
    Cruce d (Dest d x) := by
  by_cases p : 3≤Dest (d+1) x
  · have t : Cuenta (d+1) x ≤ Umbral q := le_of_not_gt (fun e => g ⟨p,e⟩)
    exact Or.inr ((pierde_iff hx d).mp (t.trans_lt h.2))
  · rw [avanza_dest, T] at p
    have t := h.1
    exact Or.inl (by split at p <;> omega)

theorem gana (o : x%2=1) (g : Optimo x) (d : ℕ) :
    1<Cuenta d x := by
  have e := (CodexBCapas.salto (show CodexBFijo.Gana x (d+1) x from ⟨rfl,g _⟩)).mpr o
  unfold CodexBCapas.Salto at e
  rw [←g] at e
  have hx : 0<x := by omega
  have k : 0<bruto (d+1) x := by unfold bruto;positivity
  unfold Cuenta Dest
  rw [lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast e


theorem separacion {u v a b : ℕ} (h : 3^u*(3*a)<3^v*b)
    (p : 3^v*b<3^u*(3*a+1)) : 9*a<b := by
  have s : v<u := by
    by_contra! r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
    rw [pow_add,mul_assoc] at p h
    have g := Nat.lt_of_mul_lt_mul_left h
    have t := Nat.lt_of_mul_lt_mul_left p
    omega
  have t : 3^v*3 ≤ 3^u := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) s
  apply Nat.lt_of_mul_lt_mul_left (a:=3^v)
  linarith only [h,Nat.mul_le_mul_right (3*a) t]

theorem sincroniza (h : ∀ d, 1<Cuenta d x) (p : 0<x) :
    Optimo x ∨ ∃ z, 9*z<x ∧ z%2=1 ∧ Representa x z := by
  obtain ⟨z,hz,r⟩ := representante p
  obtain ⟨D,t⟩ := tardio r
  have w := t (D+1) (by omega)
  have b : 0<bruto (D+1) x := by unfold bruto;positivity
  have f := h D
  unfold Cuenta Dest at f
  rw [lt_div_iff₀ (by positivity),one_mul] at f
  have u : bruto (D+1) x<2*minimo D (iterar (D+1) x) := by exact_mod_cast f
  have v := menor (D+1) x
  have o := (CodexBCapas.salto w).mp (v.trans_lt u)
  rw [←w.2] at v
  rcases lt_or_eq_of_le v with g|eq
  · right
    refine ⟨z,?_,o,r⟩
    have low := primera D z
    rw [w.1] at low
    have e := separa D z
    rw [o,mul_one] at e
    have t1 : bruto (D+1) z=3^peso D (T z)*(3*z) := by
      rw [bruto,peso,o,pow_add,pow_one];ring
    rw [t1] at g e
    exact separacion (v:=peso (D+1) x) g (by
      change bruto (D+1) x<_
      linarith only [e,u,low])
  · left
    intro i
    have u1 := t (D+1+i) (by omega)
    have c1 : bruto (D+1+i) z=bruto (D+1+i) x := by
      rw [ultimo (D+1) i z,ultimo (D+1) i x,w.1,eq]
    have po : bruto (D+1+i) x=minimo (D+1+i) (iterar (D+1+i) x) := c1.symm.trans u1.2
    rw [add_comm (D+1) i] at po
    exact prefijo (j:=D+1) po

end CodexBPerdidas

#print axioms CodexBPerdidas.impar
#print axioms CodexBPerdidas.inicio
#print axioms CodexBPerdidas.producto
#print axioms CodexBPerdidas.pierde_iff
#print axioms CodexBPerdidas.ultima
#print axioms CodexBPerdidas.deja
#print axioms CodexBPerdidas.gana
#print axioms CodexBPerdidas.sincroniza
