/- Entre dos desacuerdos consecutivos el peso de la ventana permanece
   fijo. Su último paso cambia el peso en una unidad. -/
import AlturaMovil
namespace Camaleonas
open Salidas TresUnos Real Finset
variable {h n x y : ℕ}

def PisoVentana (x : ℕ) := ∀ i, 2^71≤ iterar i x

theorem PisoVentana.avanzar (hp : PisoVentana x) (i : ℕ) :
    PisoVentana (iterar i x) := fun j => by rw [←sumar]; exact hp _

theorem PisoVentana.positivo (hp : PisoVentana x) : 0<x :=
  lt_of_lt_of_le (by decide : 0<2^71) (hp 0)

theorem peso_trasladado (h n x : ℕ) :
    peso h (iterar n x)+ventajas n (iterar h x) x =
    peso h x+ventajas n x (iterar h x) := by
  have he := PasoGiro.producto_pesos n h x
  rw [add_comm n h,PasoGiro.producto_pesos] at he
  have hv := ventaja_peso n x (iterar h x)
  omega

theorem elegir_primero (hd : 0<desacuerdos n x y) :
    ∃ i, i<n ∧ desacuerdos i x y=0 ∧ desacuerdos (i+1) x y=1 := by
  induction n with
  | zero => simp [desacuerdos,ventajas] at hd
  | succ n ih =>
    by_cases hv : 0<desacuerdos n x y
    · obtain ⟨i,hi,hu,he⟩ := ih hv
      exact ⟨i,by omega,hu,he⟩
    refine ⟨n,by omega,by omega,?_⟩
    have he : desacuerdos 1 (iterar n x) (iterar n y)≤1 := by
      simp only [desacuerdos,ventajas,ventaja]
      split <;> split <;> omega
    rw [desacuerdos_suma] at hd ⊢
    omega

noncomputable def factorVentana (h p : ℕ) : ℝ := max 1 (317*p/(200*h))

theorem factor_ge (h p : ℕ) : 1≤factorVentana h p := le_max_left _ _

theorem peso_inicial (hp : PisoVentana x) (hm : iterar h x≤x) :
    peso h x≤631*h/1000 := by
  have h0 := hp.positivo
  have hx := log_recorrido h0 h
  have hy := log_le_log (by exact_mod_cast PasoGiro.iterado_positivo h0 h : 0<(iterar h x:ℝ))
    (by exact_mod_cast hm : (iterar h x:ℝ)≤x)
  have he : 0≤∑ i ∈ range h, errorImpar (iterar i x) :=
    sum_nonneg fun i _ => (signo_error (PasoGiro.iterado_positivo h0 i)).1
  obtain ⟨_,h2,h3,_⟩ := bandas_log
  have ha := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)
  have hb := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (peso h x))
  unfold brechaCiclo at hx
  have hc : (peso h x:ℝ)*1000 ≤ 631*h := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  exact (Nat.le_div_iff_mul_le (by decide : 0<1000)).mpr (by exact_mod_cast hc)

theorem cambio_por_peso (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x) :
    alturaMovil h (T x)-alturaMovil h x ≤ factorVentana h (peso h x)-1 := by
  have h0 := hp.positivo
  have hx := log_recorrido h0 h
  unfold brechaCiclo at hx
  have h2 : 0<log 2 := log_pos (by norm_num)
  have hh' : (0:ℝ)<h := by positivity
  have herr : ∑ i ∈ range h, errorImpar (iterar i x) ≤ 1/10^10 := by
    apply le_trans (b:=∑ _i ∈ range h, (1:ℝ)/(3*2^71))
    · apply sum_le_sum
      intro i _
      have hi : (2:ℝ)^71≤ iterar i x := by exact_mod_cast hp i
      exact (signo_error (PasoGiro.iterado_positivo h0 i)).2.trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [sum_const,card_range,nsmul_eq_mul]
    have : (h:ℝ)≤5264 := by exact_mod_cast ht
    linarith
  rw [cambio_altura,bitsDe,bitsDe,←sub_div,div_le_iff₀ hh',div_le_iff₀ h2]
  obtain ⟨hl,_,_,hu⟩ := bandas_log
  by_cases hz : peso h x=0
  · have he := mul_le_mul_of_nonneg_left hl hh'.le
    have hw := mul_nonneg (mul_nonneg (sub_nonneg.mpr (factor_ge h (peso h x))) hh'.le) h2.le
    rw [hz,Nat.cast_zero] at hx
    linarith [show (1:ℝ)≤h by exact_mod_cast hh]
  have h3 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (peso h x))
  have h4 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (peso h x))
  have hw : 317*(peso h x:ℝ)≤factorVentana h (peso h x)*(200*h) :=
    (div_le_iff₀ (by positivity : (0:ℝ)<200*h)).mp (le_max_right _ _)
  have he := mul_le_mul_of_nonneg_right hw h2.le
  linarith [show (1:ℝ)≤peso h x by exact_mod_cast (show 1≤peso h x by omega)]

theorem tramo_constante (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x)
    (hd : desacuerdos n x (iterar h x)=0) :
    alturaMovil h (iterar (n+1) x) ≤ alturaMovil h x+
      ((n:ℝ)+1)*(factorVentana h (peso h x)-1) := by
  induction n with
  | zero =>
    simp only [iterar,Nat.cast_zero,zero_add,one_mul]
    linarith [cambio_por_peso hh ht hp]
  | succ n ih =>
    have he := peso_trasladado h (n+1) x
    have hy : peso h (iterar (n+1) x)=peso h x := by unfold desacuerdos at hd; omega
    rw [desacuerdos_suma] at hd
    have hu := cambio_por_peso hh ht (hp.avanzar (n+1))
    rw [hy] at hu
    rw [sumar (n+1) 1,show iterar 1 (iterar (n+1) x)=T (iterar (n+1) x) by rfl]
    push_cast
    linarith [ih (by omega)]

theorem cierra_tramo (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x)
    (hn : x≠iterar h x) (hd : desacuerdos n x (iterar h x)=0) :
    ((n+1:ℕ):ℝ)≤alturaMovil h x ∧
    alturaMovil h (iterar (n+1) x) ≤ factorVentana h (peso h x)*alturaMovil h x := by
  have hi := plazo_movil hh hp.positivo hn hd
  refine ⟨by push_cast; exact hi,?_⟩
  have he := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (factor_ge h (peso h x)))
  linarith [tramo_constante hh ht hp hd]

#print axioms peso_inicial
#print axioms cambio_por_peso
#print axioms cierra_tramo
end Camaleonas
