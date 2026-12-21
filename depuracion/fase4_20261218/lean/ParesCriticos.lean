import TablaCritica

/- En el recuento formal ambos pares incluyen el bit de destino.
   Al concatenar no hace falta corregir la frontera. -/
namespace Visitas
open Salidas Reinicios Cota Finset Real
noncomputable section
variable {j k i b m q L x : ℕ}

def lam := logb 2 3
def delta := 2 - lam
def perdida (j x : ℕ) : ℝ := (j:ℝ) - lam * peso j x
def ccero (x : ℕ) := if x%2=0 ∧ T x%2=0 then 1 else 0
def cuno (x : ℕ) := if x%2=1 ∧ T x%2=1 then 1 else 0
def ceros : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,x => ccero x + ceros j (T x)
def unos : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,x => cuno x + unos j (T x)

def saldo (j x : ℕ) : ℝ := (ceros j x:ℝ) - perdida j x

theorem dos_tres : (2:ℝ)^lam = 3 := rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem identidad (j x : ℕ) :
    unos j x + j + x%2 = ceros j x + 2*peso j x + iterar j x%2 := by
  induction j generalizing x with
  | zero => simp [unos,ceros,peso,iterar]
  | succ j ih =>
    have g := ih (T x)
    rw [unos,ceros,peso,iterar,ccero,cuno]
    split_ifs <;> omega

theorem impar (h : x%2=1) (e : iterar j x%2=1) :
    saldo j x = unos j x - delta * peso j x := by
  have k := identidad j x
  rw [h,e] at k
  have z : (unos j x:ℝ)+j=ceros j x+2*(peso j x:ℝ) := by
    exact_mod_cast Nat.add_right_cancel k
  unfold saldo perdida delta
  linarith

theorem junta (i j x : ℕ) : perdida (i+j) x = perdida i x + perdida j (iterar i x) := by
  simp only [perdida,sumaPeso,Nat.cast_add]
  ring

theorem perdida_suma (j x : ℕ) : perdida (j+1) x = (1-lam*(x%2:ℕ)) + perdida j (T x) := by
  simp only [perdida,peso,Nat.cast_add,Nat.cast_one]
  ring

theorem cero (x : ℕ) : perdida 0 x = 0 := by simp [perdida,peso]

theorem une_ceros (i j x : ℕ) : ceros (i+j) x = ceros i x + ceros j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [ceros,iterar]
  | succ i ih =>
    rw [Nat.succ_add,ceros,iterar,ceros,ih,Nat.add_assoc]

theorem une_unos (i j x : ℕ) : unos (i+j) x = unos i x + unos j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [unos,iterar]
  | succ i ih =>
    rw [Nat.succ_add,unos,iterar,unos,ih,Nat.add_assoc]

theorem une_saldo (i j x : ℕ) : saldo (i+j) x = saldo i x + saldo j (iterar i x) := by
  simp only [saldo,une_ceros,junta,Nat.cast_add]
  ring

theorem sin_tiempo (x : ℕ) : saldo 0 x = 0 := by simp [saldo,cero,ceros]

theorem razon (j x : ℕ) : (2:ℝ)^perdida j x = 2^j/3^peso j x := by
  rw [perdida,rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,
    rpow_mul_natCast (by norm_num : (0:ℝ)≤2),dos_tres]

def Record (b x : ℕ) : Prop := ∀ i≤b, perdida i x ≤ perdida b x
def Pico (L q x : ℕ) : Prop := q≤L ∧ ∀ i≤L, perdida i x ≤ perdida q x

theorem origen (x : ℕ) : Record 0 x := by
  rintro i hi
  rw [show i=0 by omega]

theorem tope_record (h : Record b x) : 0≤perdida b x := by
  simpa only [cero] using h 0 (by omega)

theorem toma (L x : ℕ) : ∃ q, Pico L q x := by
  obtain ⟨q,f,h⟩ := exists_max_image (range (L+1)) (fun n => perdida n x)
    ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨q,Nat.le_of_lt_succ (mem_range.mp f),fun i hi => h i (mem_range.mpr (by omega))⟩

theorem concatenado (r : Record b x) (p : Pico L q (iterar b x)) : Record (b+q) x := by
  intro i hi
  rw [junta]
  rcases Nat.le_total i b with a|a
  · have k := p.2 0 (by omega)
    rw [cero] at k
    exact (r i a).trans (le_add_of_nonneg_right k)
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [junta]
    exact add_le_add_right (p.2 u ((Nat.le_of_add_le_add_left hi).trans p.1)) _

theorem corta (r : Record b x) : MaximoPerdida.Corta b x := by
  apply MaximoPerdida.comparacion.mpr
  intro i hi
  have a := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (r i hi)
  rw [razon,razon,div_le_div_iff₀ (by positivity) (by positivity)] at a
  unfold CorreccionMedia.factor
  exact_mod_cast a

def ancho (m b x : ℕ) : ℝ := (m:ℝ) - perdida b x
def largo (m b x : ℕ) : ℕ := ⌊ancho m b x⌋₊

theorem cabe (h : Record b x) (m : ℕ) : largo m b x ≤ m := by
  have g : ancho m b x ≤ (m:ℝ) := sub_le_self _ (tope_record h)
  simpa only [largo,Nat.floor_natCast] using Nat.floor_mono g

theorem cambia (m b q x : ℕ) :
    ancho m (b+q) x = ancho m b x - perdida q (iterar b x) := by
  rw [ancho,ancho,junta]
  ring

end
end Visitas

#print axioms Visitas.identidad
#print axioms Visitas.impar
#print axioms Visitas.une_saldo
#print axioms Visitas.concatenado
#print axioms Visitas.corta
