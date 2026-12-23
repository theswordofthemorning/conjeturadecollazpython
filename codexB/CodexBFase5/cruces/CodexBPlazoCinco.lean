import CodexBFechaOptima

/- Codex B · Plazos finitos comprobables con enteros. El plazo que
   permite 2^i ≤ x^5 contiene una cita óptima para casi toda la clase.
   A 2^i ≤ x^4 no se consigue siquiera una cita con fecha libre en z. -/
namespace CodexBPlazoCinco
open Real Filter Topology Salidas CodexBFechaOptima CodexBFechaInevitable
open CodexBEscalaFechaPeso CodexBCasiEnClase CodexBSignoOptimo
open CodexBMargenMinimo
variable {z x k i : ℕ}

def plazo (k x : ℕ) := Nat.log 2 (x^k)
noncomputable def umbral (k : ℕ) := k*escala/log 2

theorem l2 : 0<log 2 := log_pos (by norm_num)

theorem orden (l : 0<x) :
    i≤plazo k x ↔ escala*i≤umbral k*log x := by
  have a : 0<(x:ℝ) := by exact_mod_cast l
  rw [plazo,Nat.le_log_iff_pow_le (by decide) (by positivity),
    umbral,div_mul_eq_mul_div,le_div_iff₀ l2,←Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,
    mul_right_comm (k:ℝ) escala,mul_assoc escala,mul_comm ((k:ℝ)*log x) escala]
  exact (mul_le_mul_iff_right₀ CodexBEscalaFechaPeso.pos).symm

theorem valores : umbral 4<2 ∧ 2<umbral 5 := by
  have a := log_lt_log (show (0:ℝ)<(4/3)^4 by norm_num)
    (show (4/3:ℝ)^4<2^2 by norm_num)
  have b := log_lt_log (show (0:ℝ)<2^2 by norm_num)
    (show (2:ℝ)^2<(4/3)^5 by norm_num)
  rw [log_pow,log_pow] at a b
  rw [umbral,umbral,div_lt_iff₀ l2,lt_div_iff₀ l2]
  norm_num only [Nat.cast_ofNat] at a b ⊢
  exact ⟨a,b⟩

theorem cinco (v : 0<z) :
    Casi z (fun n=>∃ i≤plazo 5 n, ∃ j≤plazo 5 n, Optima z n i j) := by
  obtain ⟨p,q,h⟩ := CodexBFechaOptima.existe v
  apply (cabe h (sub_pos.mpr valores.2)).desde
  filter_upwards [eventually_gt_atTop 0] with n l
  rintro _ ⟨i,j,t,k,a⟩
  rw [add_sub_cancel] at k a
  exact ⟨i,(orden l).mpr k,j,(orden l).mpr a,t⟩

theorem cuatro (z : ℕ) :
    Casi z (fun n=>∀ i≤plazo 4 n, ∀ j, iterar i n≠iterar j z) := by
  have p : 0<(2-umbral 4)/2 := by linarith [valores.1]
  apply (barrera z p).desde
  filter_upwards [eventually_gt_atTop 1] with n l
  intro _ h i u j e
  have b := mul_pos p (log_pos (show 1<(n:ℝ) by exact_mod_cast l))
  have t := (orden (by omega : 0<n)).mp u
  linarith only [t,b,h i j e]

def Pasa (z k a x : ℕ) := ∃ i≤plazo k x, ∃ j≤plazo k x,
  iterar i x=iterar j z ∧ 10^gasto x z i j<x^a

instance (z k a x : ℕ) : Decidable (Pasa z k a x) := by
  unfold Pasa
  infer_instance

theorem correcto {a : ℕ} (q : Pasa z k a x) :
    CodexBClaseComun.Clase z x ∧ 10^minimo z x<x^a := by
  obtain ⟨i,_,j,_,e,t⟩ := q
  exact ⟨(CodexBIdentidad.shortcut _ _).mpr ⟨_,_,e⟩,
    (Nat.pow_le_pow_right (by decide) (menor e)).trans_lt t⟩

theorem todas (v : 0<z) :
    Casi z (fun x=>∀ a, Pasa z 5 a x ↔ 10^minimo z x<x^a) := by
  apply (cinco v).para
  rintro n _ ⟨i,p,j,q,r,t⟩ a
  exact ⟨fun h=>(correcto h).2,fun h=>⟨i,p,j,q,r,by rwa [t]⟩⟩

end CodexBPlazoCinco
#print axioms CodexBPlazoCinco.orden
#print axioms CodexBPlazoCinco.cinco
#print axioms CodexBPlazoCinco.cuatro
#print axioms CodexBPlazoCinco.correcto
#print axioms CodexBPlazoCinco.todas
