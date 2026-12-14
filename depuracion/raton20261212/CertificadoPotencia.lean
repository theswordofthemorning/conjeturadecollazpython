/- Un encuentro a fecha fija certifica una llegada acotada en los centros bajos. -/
import VerticePotencia
namespace VerticePotencia
open Salidas TresUnos Copa PruebaM FrecuenciaRama

def Hasta (h x : Nat) := ∃ i, i≤h ∧ iterar i x=1

theorem Hasta.llega {h x : Nat} (hh : Hasta h x) : Llega x := by
  obtain ⟨i,_,he⟩ := hh
  exact ⟨i,he⟩

theorem sobrevive {x : Nat} (hx : 0<x) (h : Nat) (hn : ¬Hasta (h+71) x) :
    0<iterar h x ∧ 2^(5*h)*(iterar h x)^5≤2^(8*peso h x)*x^5 := by
  induction h generalizing x with
  | zero => simp only [iterar,peso,Nat.mul_zero,Nat.pow_zero]; exact ⟨hx,Nat.le_refl _⟩
  | succ h ih =>
    have hs : 32<x := by
      by_cases hu : x<33
      · have he := chicos ⟨x,hu⟩ hx
        change iterar 70 x ∈ [1,2] at he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        apply False.elim
        apply hn
        rcases he with he|he
        · exact ⟨70,by omega,he⟩
        exact ⟨70+1,by omega,by rw [sumar,he]; decide⟩
      omega
    have ht : 0<T x := by unfold T; split <;> omega
    have hh : ¬Hasta (h+71) (T x) := by
      rintro ⟨i,hi,he⟩
      exact hn ⟨i+1,by omega,he⟩
    obtain ⟨hp,he⟩ := ih ht hh
    refine ⟨hp,?_⟩
    rw [peso,iterar,Nat.mul_succ,Nat.mul_add 8,Nat.pow_add,Nat.pow_add]
    have hv := Nat.mul_le_mul_left (2^5) he
    rw [Nat.mul_left_comm (2^5) (2^(8*_)),←Nat.mul_assoc,Nat.mul_comm (2^5) (2^(5*h))] at hv
    rw [Nat.mul_assoc (2^(8*_))]
    exact Nat.le_trans hv (Nat.mul_le_mul_left _ (paso_cinco hs))

theorem cierre {x h d : Nat} (hx : 0<x) (hd : x^5≤2^d)
    (hc : 8*peso h x+d<5*h) : Hasta (h+71) x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hp,he⟩ := sobrevive hx h hn
  have hu := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=5) hp))
    (Nat.le_trans he (Nat.mul_le_mul_left _ hd))
  rw [←Nat.pow_add] at hu
  exact Nat.not_le_of_lt hc ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hu)

theorem peso_tope {x y c p w h k : Nat} (hc : 0<c) (hw : 0<w)
    (he : iterar (h+k) (x+2^h*(c*w))=iterar (h+k) (y+2^h*(3^p*w))) :
    p+peso h y ≤ k+(peso h x+FrecuenciaRama.coste x c) := by
  have hv : iterar k (vecino h x c w)=iterar k (vecino h y (3^p) w) := by
    unfold vecino
    rwa [←sumar,←sumar]
  have hl := (envolvente (Nat.le_refl k) (vecino h y (3^p) w)).1
  rw [←hv] at hl
  have h1 := Nat.le_trans hl (envolvente (Nat.le_refl k) (vecino h x c w)).2
  have ht : 3^(p+peso h y)*w ≤ vecino h y (3^p) w+1 := by
    unfold vecino
    rw [trasladar,Nat.add_comm p,Nat.pow_add,Nat.mul_assoc]
    omega
  have hu := Nat.le_trans (Nat.le_trans ht h1)
    (Nat.mul_le_mul_left (3^k) (banda_vecino hc hw x h).2)
  rw [←Nat.mul_assoc,←Nat.pow_add] at hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_mul_le_mul_right hu hw)

theorem logaritmo_corto {h : Nat} (hh : 128≤h) : 13*h.log2+36<h := by
  have hv (a : Nat) (ha : 7≤a) : 13*a+36<2^a := by
    induction ha with
    | refl => decide
    | @step a _ ih => rw [Nat.pow_succ]; omega
  exact Nat.lt_of_lt_of_le (hv h.log2 ((Nat.le_log2 (by omega)).mpr hh))
    (Nat.log2_self_le (by omega))

theorem certificar {x h : Nat} (hh : 128≤h) (hx : 0<x) (hu : x≤h)
    (he : iterar (h+h.log2) (2^h+1)=iterar (h+h.log2) (2^h+x)) :
    Hasta (h+71) x := by
  have hi := peso_tope (x:=1) (y:=x) (p:=0) (h:=h) (k:=h.log2)
    (by decide : 0<1) (by decide : 0<1) (by simpa only [Nat.pow_zero,Nat.mul_one,Nat.add_comm] using he)
  rw [(uno h).2,show FrecuenciaRama.coste 1 1=2 by decide] at hi
  apply cierre (d:=5*(h.log2+1)) hx
  · rw [Nat.mul_comm 5, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hu (Nat.le_of_lt Nat.lt_log2_self)) _
  have := logaritmo_corto hh
  omega

theorem subir_z {h : Nat} (hh : 4≤h) (n : Nat) :
    Z (2^(h-2)+n)=Z n+2^h*(3^n*cociente h) := by
  have hq := FijoP.expansion (h-3) 1
  rw [Nat.mul_one,Nat.sub_add_cancel (by omega : 3≤h)] at hq
  rw [Nat.add_comm _ n,show 2^(h-2)=2*2^(h-3) by rw [←Nat.pow_succ',Nat.succ_eq_add_one,show h-3+1=h-2 by omega]]
  exact levantar hq

theorem certificar_z {n h : Nat} (hh : 128≤h) (hn : 0<n)
    (he : iterar (h+h.log2) (Z (2^(h-2)+1))=iterar (h+h.log2) (Z (2^(h-2)+n))) :
    Hasta (n+(h+71)) (M n) := by
  rw [subir_z (by omega),subir_z (by omega)] at he
  have hw : 0<cociente h := by
    have h1 := FijoP.fijo (k:=3) (s:=1) (by decide) 1 (h-4)
    rw [show 1+(h-4)=h-3 by omega,FijoP.residuo] at h1
    unfold cociente
    omega
  have hi := peso_tope (by decide : 0<3^1) hw he
  have hv : peso h (Z 1)=h/2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1≤h)
    rw [hk,Nat.add_comm,peso,show T (Z 1)=1 by decide,show Z 1%2=0 by decide,(uno k).2]
    omega
  rw [hv,show FrecuenciaRama.coste (Z 1) (3^1)=3 by decide] at hi
  have ha := suma_uno n
  have hp : 0<Z n := by have := Nat.pow_le_pow_right (by decide : 0<3) hn; omega
  have hd : (Z n)^5≤2^(8*n) := by
    have hu := Nat.pow_le_pow_left (show Z n≤3^n by omega) 5
    rw [←Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul] at hu
    rw [Nat.pow_mul]
    exact Nat.le_trans hu (Nat.pow_le_pow_left (by decide) _)
  have := logaritmo_corto hh
  obtain ⟨i,hl,ht⟩ := cierre (h:=h) hp hd (by omega)
  exact ⟨n+i,by omega,by rw [sumar,cima,ht]⟩

#print axioms sobrevive
#print axioms certificar
#print axioms certificar_z
end VerticePotencia
