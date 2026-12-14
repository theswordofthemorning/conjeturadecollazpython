/- El caso lejano pierde la mitad del exponente. Para el caso cercano
   se compara desde la ventana que termina en el mínimo. -/
import DesplazamientoUno
namespace Camaleonas
open Salidas TresUnos Real
variable {h n x s t : ℕ}

theorem periodo_lejano (hp : 82≤s) (hn : n≤s*plazoD (16*s) (s/2)+s^2) :
    (n:ℝ) ≤ 49*(s:ℝ)^2*(4/3:ℝ)^s := by
  have hi := plazo_geometrico (s/2) (16*s) (by omega)
  have hd : (5/3:ℝ)^(s/2) ≤ (4/3:ℝ)^s := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (5/3:ℝ)≤(4/3:ℝ)^2) (s/2))
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he := (show (plazoD (16*s) (s/2):ℝ)≤3*(↑(16*s):ℝ)*(5/3:ℝ)^(s/2) by
    linarith [Nat.cast_nonneg (α:=ℝ) (16*s)]).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have ht := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s)
  have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤4/3) (n:=s)) (sq_nonneg (s:ℝ))
  have hv : (n:ℝ)≤s*(plazoD (16*s) (s/2):ℝ)+(s:ℝ)^2 := by exact_mod_cast hn
  push_cast at ht
  linarith only [ht,hu,hv]

theorem altura_desde_fase (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (ht : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) :
    ∃ u, LecturaUno (min h (n-h)) n u (desacuerdos n x (iterar h x)) ∧ iterar (min h (n-h)) u≤u ∧
      iterar (min h (n-h)) u<2^(15*s) := by
  let d := min h (n-h)
  have hd : 0<d := by unfold d; omega
  have hl : d<n := by unfold d; omega
  have hr := hc.rotacion hd hl
  have hlog := log_por_distancia hR hc hh ht hs hp
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hc.vuelta
  let m := iterar i x
  have hv : iterar n m=m := (girar_sin_tope hr i).1.vuelta
  have hx := PasoGiro.iterado_positivo hc.positivo i
  have hm' := minimo_por_rhin hR hc.largo hx hv hm
  have hn : n<2^s := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hlog)
  have hb := Nat.pow_lt_pow_left hn (by decide : 15≠0)
  rw [←pow_mul,mul_comm s] at hb
  let j := i+(n-d)
  obtain ⟨hr',he⟩ := girar_sin_tope hr j
  have hy : iterar j (iterar d x)=iterar d (iterar j x) := by rw [←sumar,add_comm,sumar]
  rw [hy] at hr' he
  have hu : iterar d (iterar j x)=m := by
    unfold j
    rw [←sumar,add_assoc,Nat.sub_add_cancel hl.le,sumar]
    exact hv
  have hf := he.trans (inverso_corto hc.vuelta ht.le)
  refine ⟨iterar j x,⟨hd,PasoGiro.iterado_positivo hc.positivo j,?_,hf⟩,?_,hu.trans_lt (hm'.trans_lt hb)⟩
  · rw [hr'.vuelta]; exact hr'.distinta
  rw [hu,show j=i+(n-d) by rfl,sumar]
  exact hm _

theorem periodo_cercano {S : ℕ} (c : LecturaUno h n x s) (hm : iterar h x≤x)
    (hb : iterar h x<2^(15*S)) (hd : h≤S^2) (hp : 82≤S)
    (he : s=2*(s/2)) (ht : 2*t^2≤s) :
    (n:ℝ)*(13/12:ℝ)^t≤21*(S:ℝ)^2*alfaGiro^s := by
  have hs := (bandas_uno c.positivo h).2
  have ha := altura_desde_minimo c.ancho c.positivo hb
  have hl : 15*S+2*h+1+1≤3*S^2 := by nlinarith
  have hu : 7*alturaUno h x≤21*(S:ℝ)^2 := by
    have hv : (↑(15*S):ℝ)+2*h+1+1≤3*(S:ℝ)^2 := by exact_mod_cast hl
    linarith
  have hw := mul_le_mul_of_nonneg_right hu (pow_nonneg alfa_positiva.le s)
  have hk : t*t≤s/2 := by rw [pow_two] at ht; omega
  have hc : LecturaUno h n x (2*(s/2)) := by rwa [←he]
  have hf := hc.ambos hm hk
  rw [←he] at hf
  exact hf.trans hw

#print axioms periodo_lejano
#print axioms altura_desde_fase
#print axioms periodo_cercano
end Camaleonas
