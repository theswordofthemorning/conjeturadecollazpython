/- La cota de cada grupo depende de su origen, nunca del máximo
   de los retardos en grupos posteriores. -/
import RetardoRelativo
namespace Camaleonas.Repeticiones
open Salidas Subespacios PasoGiro Huecos Finset
variable {b x n K r C k : ℕ} {ε : ℝ} {c : ℕ → ℕ}

theorem grupos (hf : PorBloque r C ε) (hk : 0<K)
    (he : 0<ε) (he' : ε≤1) (hc : (C:ℝ)≤ε*K)
    (hx : 0<x) (hb : x<2^b) (ha : Local x n b K c) (hs : cortes n c<r*k) :
    suma b n (fun i => (pago x c i-2*ε)/2)≤k := by
  induction k generalizing b n x c with
  | zero => simp at hs
  | succ k ih =>
    have hp : 0<b := by by_contra! hu; simp [show b=0 by omega] at hb; omega
    have pref (t : ℕ) (ht : t≤n) (hu : cortes t c≤r) :
        suma b t (fun i => (pago x c i-2*ε)/2)≤1 :=
      unidad hp (fun u hl => coste_prefijo hf hk he he' hc hx hb ha (hl.trans ht)
        ((cortes_mono hl c).trans hu))
    rw [Nat.mul_succ] at hs
    rw [Nat.cast_succ]
    by_cases hu : cortes n c≤r
    · exact (pref n le_rfl hu).trans (by simp)
    obtain ⟨t,ht,hd⟩ := partir (Nat.le_of_not_ge hu)
    have hv := cortes_suma t (n-t) c
    rw [Nat.add_sub_of_le ht,hd] at hv
    have hw := ih (iterado_positivo hx t) (salida_bits hb t) (cola ha ht) (by omega)
    simp only [pago_traslado] at hw
    rw [←Nat.add_sub_of_le ht,suma_partir]
    exact (add_le_add (pref t ht hd.le) hw).trans (add_comm _ _).le

theorem cuenta (hf : PorBloque r C ε) (hk : 0<K) (hr : 0<r)
    (he : 0<ε) (he' : ε≤1) (hc : (C:ℝ)≤ε*K)
    (hx : 0<x) (hb : x<2^b) (ha : Local x n b K c)
    (hs : (cortes n c:ℝ)≤ε*r*masa b n) :
    (1-4*ε)*masa b n≤suma b n (carga x c)+2 := by
  have hv : cortes n c<r*(cortes n c/r+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod (cortes n c) r
    have := Nat.mod_lt (cortes n c) hr
    omega
  have hd := grupos hf hk he he' hc hx hb ha hv
  rw [Nat.cast_add,Nat.cast_one] at hd
  have hu : ((cortes n c/r:ℕ):ℝ)≤ε*masa b n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<r by positivity)
    rw [mul_right_comm ε]
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self (cortes n c) r) hs
  have hw : 2*suma b n (fun i => (pago x c i-2*ε)/2)=
      suma b n (pago x c)-2*ε*masa b n := by
    unfold masa suma
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [suma_carga] at hw
  linarith

theorem escala (hf : PrecioFijo) (M : ℝ) (he : 0<ε) (he' : ε≤1) :
    ∃ K : ℕ, 0<K ∧ M≤ε*K ∧
    ∀ {n b x : ℕ} {c : ℕ → ℕ}, 0<x → x<2^b → Local x n b K c →
    (cortes n c:ℝ)≤2*M*masa b n →
    (1-4*ε)*masa b n≤suma b n (carga x c)+2 := by
  obtain ⟨r,hr,hM⟩ := elegir he (2*M)
  obtain ⟨C,hC⟩ := hf r ε he
  obtain ⟨K,hK,hv⟩ := elegir he (max M C)
  obtain ⟨hu,hw⟩ := max_le_iff.mp hv
  exact ⟨K,hK,hu,fun hx hb ha hs => cuenta hC hK hr he he' hw hx hb ha
    (hs.trans (mul_le_mul_of_nonneg_right hM (masa_pos _ _)))⟩

#check escala
#print axioms grupos
#print axioms cuenta
#print axioms escala
end Camaleonas.Repeticiones
