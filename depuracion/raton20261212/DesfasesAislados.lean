/- Una órbita inyectiva sólo admite centros lanzados a fechas cada vez más separadas. -/
import ClasesFinitas

namespace Extensiones
open Salidas TresUnos

def Alcanza (x b h : ℕ) := ∃ t, iterar (h+t) x=iterar t (U b)
def HayCentro (x h : ℕ) := ∃ b, 0<b ∧ Alcanza x b h

theorem elevada {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (y : ℕ) :
    ∃ N, ∀ b h, N<h → Alcanza x b h → ∀ k, iterar k (U b)≠y := by
  by_cases he : ∃ r s, iterar r y=iterar s x
  · obtain ⟨r,s,hr⟩ := he
    refine ⟨s,?_⟩
    rintro b h hh ⟨t,ht⟩ k hk
    have hs : iterar (k+r) (U b)=iterar s x := by rw [sumar,hk,hr]
    have hf := desplazar ht (k+r)
    have hg := desplazar hs t
    rw [Nat.add_comm t] at hf
    have := hi (hf.trans hg)
    omega
  refine ⟨0,?_⟩
  rintro b h _ ⟨t,ht⟩ k hk
  apply he
  refine ⟨t,h+t+k,?_⟩
  rw [←hk,←sumar,Nat.add_comm k t,sumar t k,←ht,←sumar]

theorem sobre_altura {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (A : ℕ) :
    ∃ N, ∀ b h, N<h → Alcanza x b h → ∀ k, A≤ iterar k (U b) := by
  induction A with
  | zero => exact ⟨0,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ A ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := elevada hi A
    refine ⟨N+M,?_⟩
    intro b h hh he k
    have := hM b h (by omega) he k
    have := hN b h (by omega) he k
    omega

theorem desde_inyectiva {x b h : ℕ} (hi : Function.Injective (fun j => iterar j x))
    (he : Alcanza x b h) (t : ℕ) : Simple (U b) t := by
  obtain ⟨u,hu⟩ := he
  intro j k _ _ hj
  have hh := desplazar hj u
  rw [Nat.add_comm j u,Nat.add_comm k u,sumar u j,sumar u k,←hu,←sumar,←sumar] at hh
  have := hi hh
  omega

theorem pequeno {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {e : ℝ} (he : 0<e) :
    ∃ N, ∀ b h, N<h → Alcanza x b h → ∀ t, 0≤logMarca b t ∧ logMarca b t<e := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*topeS/e) (by norm_num : (1:ℝ)<2)
  have hh : 2*topeS<e*2^m := by rw [mul_comm e]; exact (div_lt_iff₀ he).mp hm
  obtain ⟨N,hN⟩ := sobre_altura hi (2^(100*m))
  refine ⟨N,?_⟩
  intro b h hn ha t
  have ht := acotar_ajuste (desde_inyectiva hi ha t) (fun j _ => hN b h hn ha j)
  refine ⟨?_,lt_of_mul_lt_mul_right (lt_of_le_of_lt ht hh) (by positivity)⟩
  simpa [ajuste_cero] using (ajuste_estricto b).monotone (Nat.zero_le t)

theorem log_distintos {d : ℕ} (hd : 0<d) (k : ℕ) :
    (d:ℝ)*Real.log 2≠(k:ℝ)*Real.log 3 := by
  intro he
  rw [←Real.log_pow,←Real.log_pow] at he
  have hh := Real.log_injOn_pos (by positivity : (0:ℝ)<2^d) (by positivity : (0:ℝ)<3^k) he
  have hu : (2:ℕ)^d=3^k := by exact_mod_cast hh
  have hp : 3^k%2=1 := by
    clear he hh hu
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  cases d with
  | zero => omega
  | succ d => rw [Nat.pow_succ] at hu; omega

theorem minimo_log {d : ℕ} (hd : 0<d) (n : ℕ) :
    ∃ e : ℝ, 0<e ∧ ∀ k : ℕ, k≤n → e≤|(d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| := by
  have hp (k : ℕ) := abs_pos.mpr (sub_ne_zero.mpr (log_distintos hd k))
  induction n with
  | zero =>
    refine ⟨_,hp 0,?_⟩
    intro k hk
    rw [show k=0 by omega]
  | succ n ih =>
    obtain ⟨e,he,hk⟩ := ih
    refine ⟨_,lt_min he (hp (n+1)),?_⟩
    intro k hl
    by_cases hu : k≤n
    · exact le_trans (min_le_left _ _) (hk k hu)
    rw [show k=n+1 by omega]
    exact min_le_right _ _

theorem fuera_log {d : ℕ} {e : ℝ}
    (hm : ∀ k : ℕ, k≤d → e≤|(d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3|) (p q : ℕ) :
    e≤|(d:ℝ)*Real.log 2-(p:ℝ)*Real.log 3+(q:ℝ)*Real.log 3| := by
  have hp : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  by_cases hn : p≤q
  · have hh := hm 0 (Nat.zero_le _)
    rw [Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))] at hh
    have := mul_le_mul_of_nonneg_right (show (p:ℝ)≤q by exact_mod_cast hn) hp
    apply le_trans _ (le_abs_self _)
    linarith
  by_cases hl : p≤q+d
  · have hh := hm (p-q) (by omega)
    rw [Nat.cast_sub (by omega : q≤p),sub_mul,sub_sub_eq_add_sub] at hh
    rwa [sub_add_eq_add_sub]
  have hh := hm d le_rfl
  have hv := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)))] at hh
  have hu := mul_le_mul_of_nonneg_right (show (q:ℝ)+d≤p by exact_mod_cast (by omega : q+d≤p)) hp
  apply le_trans _ (neg_le_abs _)
  rw [add_mul] at hu
  linarith

theorem distancia_ajuste {b c u d : ℕ} {e : ℝ}
    (hm : ∀ k : ℕ, k≤d → e≤|(d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3|)
    (ht : iterar (u+d) (U b)=iterar u (U c)) :
    e≤|logMarca b (u+d)-logMarca c u| := by
  unfold logMarca
  rw [ht,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_add,add_mul]
  have hh := fuera_log hm (2*b+peso (u+d) (U b)) (2*c+peso u (U c))
  simp only [Nat.cast_add,add_mul] at hh
  apply le_trans hh
  apply le_of_eq
  congr 1
  linarith

theorem aislados {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {d : ℕ} (hd : 0<d) :
    ∃ N, ∀ h, N<h → HayCentro x h → ¬HayCentro x (h+d) := by
  obtain ⟨e,he,hm⟩ := minimo_log hd d
  obtain ⟨N,hN⟩ := pequeno hi he
  refine ⟨N,?_⟩
  rintro h hh ⟨b,_,hb⟩ ⟨c,_,hc⟩
  have hv := hN b h hh hb
  have hw := hN c (h+d) (by omega) hc
  obtain ⟨t,ht⟩ := hb
  obtain ⟨s,hs⟩ := hc
  have h1 := desplazar ht (s+d)
  have h2 := desplazar hs t
  rw [show h+t+(s+d)=h+d+s+t by omega,show t+(s+d)=s+t+d by omega] at h1
  have hn := distancia_ajuste hm (h1.symm.trans h2)
  have ha := hv (s+t+d)
  have hg := hw (s+t)
  exact hn.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem cada_vez_mas_lejos {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (D : ℕ) :
    ∃ N, ∀ h k, N<h → h<k → HayCentro x h → HayCentro x k → h+D<k := by
  induction D with
  | zero => exact ⟨0,fun _ _ _ hl _ _ => hl⟩
  | succ D ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := aislados hi (show 0<D+1 by omega)
    refine ⟨N+M,?_⟩
    intro h k hh hl ha hb
    have := hN h k (by omega) hl ha hb
    have hn := hM h (by omega) ha
    by_contra hf
    exact hn (by rwa [show h+(D+1)=k by omega])

end Extensiones

#print axioms Extensiones.sobre_altura
#print axioms Extensiones.pequeno
#print axioms Extensiones.distancia_ajuste
#print axioms Extensiones.aislados
#print axioms Extensiones.cada_vez_mas_lejos
