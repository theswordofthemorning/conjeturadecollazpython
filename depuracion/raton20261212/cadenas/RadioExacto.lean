/- Separación de ventanas con la base exacta, sin aproximación racional. -/
import PlazoExacto
namespace Camaleonas.Movil
open Salidas Real
variable {n x h s a L : ℕ}

noncomputable def radio (n a s : ℕ) : ℕ :=
  ⌊3*((anchoGiro n a s:ℝ)+2)*alfaGiro^(s/a)⌋₊+1

private theorem redondear {B p : ℕ}
    (hw : (L:ℝ)+2*(B+2)≤3*(B+2)*alfaGiro^p) :
    L<⌊3*((B:ℝ)+2)*alfaGiro^p⌋₊+1 := by
  apply Nat.lt_succ_of_le
  exact Nat.le_floor ((le_add_of_nonneg_right (by positivity : (0:ℝ)≤2*(B+2))).trans hw)

theorem separados (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s)
    (he : Separados n h a L) (ha : 0<a) :
    L<radio n a s := by
  have hr := hc.rotacion hh hu
  obtain ⟨u,_,hm⟩ := indice_minimo hr.longitud hr.vuelta
  let c := a/2*h
  let j := u+(n-c%n)
  obtain ⟨hg,hd⟩ := girar_sin_tope hr j
  have hv : iterar n (iterar u x)=iterar u x := (girar_sin_tope hr u).1.vuelta
  have hmin := minimo_por_rhin hR hc.largo (PasoGiro.iterado_positivo hc.positivo u) hv hm
  have hb := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (n.log2+1)] at hb
  have hx : iterar (a/2*h) (iterar j x)<2^(15*(n.log2+1)) := by
    change iterar c (iterar j x)<_
    rw [←fase_modulo hg.vuelta c,←sumar,show j+c%n=u+n by
      unfold j; have := Nat.mod_lt c hr.longitud; omega,sumar,hv]
    exact hmin.trans_lt hb
  have hy : iterar h (iterar j x)=iterar j (iterar h x) := by rw [←sumar,add_comm,sumar]
  have ht := hd.le.trans hs
  have hp := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right ht)).trans
    (crece_ancho (s/2))
  obtain ⟨i,hi,hi'⟩ := cuenta_separada hg he ha
  have h1 := desde_centro hg hy hp hx i hi.le
  have h2 := desde_centro hg hy hp hx (i+1) hi
  rw [Nat.succ_mul,add_comm _ h,sumar,hy] at h2
  have hw := plazo h1 h2 (hi'.trans (Nat.div_le_div_right ht))
    (girar_sin_tope (girar_sin_tope hg (i*h)).1 L).1.distinta
  exact redondear hw

theorem aproximacion (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s)
    (ha : 2≤a) :
    ∃ t k, 0<t ∧ t<a ∧ CercaMultiplo n h t k (radio n a s) := by
  by_contra! hf
  let B := radio n a s
  have aux (t : ℕ) (ht : 0<t) (hta : t<a) : B≤t*h%n ∧ t*h%n+B≤n := by
    have h1 := hf t (t*h/n) ht hta
    have h2 := hf t (t*h/n+1) ht hta
    unfold CercaMultiplo at h1 h2
    rw [Nat.succ_mul] at h2
    have h3 := Nat.mod_add_div (t*h) n
    rw [mul_comm n] at h3
    have h4 := Nat.mod_lt (t*h) (show 0<n by omega)
    unfold B
    omega
  have he : Separados n h a B := ⟨by have := aux 1 (by decide) (by omega); omega,aux⟩
  exact Nat.lt_irrefl B (separados hR hc hh hu hs he (by omega))

#print axioms aproximacion
end Camaleonas.Movil
