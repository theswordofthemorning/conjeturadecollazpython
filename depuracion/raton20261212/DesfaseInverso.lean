/- En la orientación inversa importa la altura de U al arrancar la otra trayectoria. -/
import DesfasesAislados

namespace Extensiones
open Salidas TresUnos

def Adelantada (x b h : ℕ) := ∃ t, iterar t x=iterar (h+t) (U b)
def HayAlta (x B h : ℕ) := ∃ b, 0<b ∧ B < iterar h (U b) ∧ Adelantada x b h

theorem acotar_inicio {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (y : ℕ) :
    ∃ B, ∀ b h, B < iterar h (U b) → Adelantada x b h → ∀ k, iterar k (U b)≠y := by
  by_cases he : ∃ r s, iterar r y=iterar s x
  · obtain ⟨r,s,hr⟩ := he
    refine ⟨2^s*iterar r y,?_⟩
    rintro b h hh ⟨t,ht⟩ k hk
    have hs : iterar (k+r) (U b)=iterar s x := by rw [sumar,hk,hr]
    have hf := desplazar ht (k+r)
    have hg := desplazar hs (h+t)
    rw [Nat.add_comm (h+t)] at hf
    have hu := hi (hf.trans hg)
    have hv : iterar s (iterar h (U b))=iterar r y := by
      rw [←sumar,show h+s=k+r by omega, sumar,hk]
    have ha := (PodaM.intervalo s (iterar h (U b))).1
    rw [hv] at ha
    exact hh.not_ge ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3))).trans ha)
  refine ⟨0,?_⟩
  rintro b h _ ⟨t,ht⟩ k hk
  apply he
  refine ⟨h+t,t+k,?_⟩
  rw [←hk,←sumar,Nat.add_comm k,sumar (h+t) k,←ht,←sumar]

theorem altura_inversa {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (A : ℕ) :
    ∃ B, ∀ b h, B < iterar h (U b) → Adelantada x b h → ∀ k, A≤ iterar k (U b) := by
  induction A with
  | zero => exact ⟨0,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ A ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := acotar_inicio hi A
    refine ⟨N+M,?_⟩
    intro b h hh he k
    have := hM b h (by omega) he k
    have := hN b h (by omega) he k
    omega

theorem pequena_inversa {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {e : ℝ} (he : 0<e) :
    ∃ B, ∀ b h, B < iterar h (U b) → Adelantada x b h → ∀ t, 0≤logMarca b t ∧ logMarca b t<e := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*topeS/e) (by norm_num : (1:ℝ)<2)
  have hh : 2*topeS<e*2^m := by rw [mul_comm e]; exact (div_lt_iff₀ he).mp hm
  obtain ⟨B,hB⟩ := altura_inversa hi (2^(100*m))
  refine ⟨B,?_⟩
  rintro b h hn ha t
  have hp := hB b h hn ha
  have hs : Simple (U b) t := by
    obtain ⟨u,hu⟩ := ha
    intro j k _ _ hj
    have hh := desplazar hj (h+u)
    rw [Nat.add_comm j,Nat.add_comm k,sumar (h+u) j,sumar (h+u) k,←hu,←sumar,←sumar] at hh
    have := hi hh
    omega
  have ht := acotar_ajuste hs (fun j _ => hp j)
  refine ⟨?_,lt_of_mul_lt_mul_right (lt_of_le_of_lt ht hh) (by positivity)⟩
  simpa [ajuste_cero] using (ajuste_estricto b).monotone (Nat.zero_le t)

theorem inversos_separados {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {d : ℕ} (hd : 0<d) :
    ∃ B, ∀ h, HayAlta x B h → ¬HayAlta x B (h+d) := by
  obtain ⟨e,he,hm⟩ := minimo_log hd d
  obtain ⟨B,hB⟩ := pequena_inversa hi he
  refine ⟨B,?_⟩
  rintro h ⟨b,_,hh,hb⟩ ⟨c,_,hk,hc⟩
  have hv := hB b h hh hb
  have hw := hB c (h+d) hk hc
  obtain ⟨t,ht⟩ := hb
  obtain ⟨s,hs⟩ := hc
  have h1 := desplazar ht s
  have h2 := desplazar hs t
  rw [Nat.add_comm s t,show h+d+s+t=h+t+s+d by omega] at h2
  have hn := distancia_ajuste hm (h2.symm.trans h1)
  have ha := hv (h+t+s)
  have hg := hw (h+t+s+d)
  exact hn.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem separar_altas {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (D : ℕ) :
    ∃ B, ∀ h k, h<k → HayAlta x B h → HayAlta x B k → h+D<k := by
  induction D with
  | zero => exact ⟨0,fun _ _ hl _ _ => hl⟩
  | succ D ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := inversos_separados hi (show 0<D+1 by omega)
    refine ⟨N+M,?_⟩
    rintro h k hl ⟨b,hb,hh,ha⟩ ⟨c,hc,hk,hd⟩
    have := hN h k hl ⟨b,hb,by omega,ha⟩ ⟨c,hc,by omega,hd⟩
    have hn := hM h ⟨b,hb,by omega,ha⟩
    by_contra hf
    apply hn
    rw [show h+(D+1)=k by omega]
    exact ⟨c,hc,by omega,hd⟩

theorem agotar_sitios (x B : ℕ) :
    ∃ K, ∀ y, y≤B → (∃ t, iterar t x=iterar t y) → iterar K x=iterar K y := by
  have para_uno (y : ℕ) : ∃ k, (∃ t, iterar t x=iterar t y) → iterar k x=iterar k y := by
    by_cases h : ∃ t, iterar t x=iterar t y
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun he => False.elim (h he)⟩
  induction B with
  | zero =>
    obtain ⟨k,hk⟩ := para_uno 0
    refine ⟨k,?_⟩
    intro y hy
    rwa [show y=0 by omega]
  | succ B ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨m,hm⟩ := para_uno (B+1)
    refine ⟨k+m,?_⟩
    intro y hy hs
    by_cases hh : y≤B
    · exact desplazar (hk y hh hs) m
    rw [show y=B+1 by omega] at hs ⊢
    rw [Nat.add_comm]
    exact desplazar (hm hs) k

theorem tramo_inverso {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (D : ℕ) :
    ∃ K, ∀ h k b c, 0<b → 0<c → h<k → k≤h+D → Adelantada x b h → Adelantada x c k →
      iterar K x=iterar (h+K) (U b) ∨ iterar K x=iterar (k+K) (U c) := by
  obtain ⟨B,hB⟩ := separar_altas hi D
  obtain ⟨K,hK⟩ := agotar_sitios x B
  refine ⟨K,?_⟩
  rintro h k b c hb hc hl hr ⟨t,ht⟩ ⟨u,hu⟩
  by_cases hh : iterar h (U b)≤B
  · left
    rw [sumar h K]
    exact hK _ hh ⟨t,by rwa [←sumar]⟩
  by_cases hk : iterar k (U c)≤B
  · right
    rw [sumar k K]
    exact hK _ hk ⟨u,by rwa [←sumar]⟩
  exact False.elim ((Nat.not_lt_of_ge hr) (hB h k hl ⟨b,hb,by omega,t,ht⟩ ⟨c,hc,by omega,u,hu⟩))

def AdelantosCercanos (x D : ℕ) := ∀ N, ∃ h k b c,
    N<h ∧ h<k ∧ k≤h+D ∧ 0<b ∧ 0<c ∧ Adelantada x b h ∧ Adelantada x c k

theorem sin_repetir {x b K : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {t u : ℕ} (ht : iterar K x=iterar t (U b)) (hu : iterar K x=iterar u (U b)) : t=u := by
  have hh := desplazar ht u
  have hg := desplazar hu t
  rw [Nat.add_comm t u] at hh
  have := hi (hh.trans hg.symm)
  omega

theorem limitar_indices {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (K n : ℕ) :
    ∃ N, ∀ b t, b≤n → iterar K x=iterar t (U b) → t≤N := by
  have uno (b : ℕ) : ∃ N, ∀ t, iterar K x=iterar t (U b) → t≤N := by
    by_cases h : ∃ t, iterar K x=iterar t (U b)
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ ht => le_of_eq (sin_repetir hi ht hu)⟩
    exact ⟨0,fun t ht => False.elim (h ⟨t,ht⟩)⟩
  induction n with
  | zero =>
    obtain ⟨N,hN⟩ := uno 0
    refine ⟨N,?_⟩
    intro b t hb ht
    exact hN t (by rwa [show b=0 by omega] at ht)
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := uno (n+1)
    refine ⟨N+M,?_⟩
    intro b t hb ht
    by_cases hh : b≤n
    · have := hN b t hh ht
      omega
    rw [show b=n+1 by omega] at ht
    have := hM t ht
    omega

theorem infinitas_entradas {x D : ℕ} (hi : Function.Injective (fun j => iterar j x))
    (ha : AdelantosCercanos x D) :
    ∃ K, ∀ n, ∃ b t, n<b ∧ n<t ∧ iterar t (U b)=iterar K x := by
  obtain ⟨K,hK⟩ := tramo_inverso hi D
  refine ⟨K,?_⟩
  intro n
  obtain ⟨N,hN⟩ := limitar_indices hi K n
  obtain ⟨h,k,b,c,hn,hl,hr,hb,hc,hg,hd⟩ := ha (N+n)
  rcases hK h k b c hb hc hl hr hg hd with hf|hf
  · refine ⟨b,h+K,?_,by omega,hf.symm⟩
    by_contra hh
    have := hN b _ (by omega) hf
    omega
  refine ⟨c,k+K,?_,by omega,hf.symm⟩
  by_contra hh
  have := hN c _ (by omega) hf
  omega

end Extensiones

#print axioms Extensiones.acotar_inicio
#print axioms Extensiones.altura_inversa
#print axioms Extensiones.pequena_inversa
#print axioms Extensiones.inversos_separados
#print axioms Extensiones.separar_altas
#print axioms Extensiones.tramo_inverso
#print axioms Extensiones.infinitas_entradas
