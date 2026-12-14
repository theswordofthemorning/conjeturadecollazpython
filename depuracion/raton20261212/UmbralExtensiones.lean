/- Dos escalas de igual longitud. El umbral es una fracción exponencialmente pequeña. -/
import CuentaExtensiones
import VecinoRama
namespace Extensiones
open Salidas TresUnos Copa PodaM FrecuenciaRama

theorem tamano {l s : List Nat} (hu : l.Nodup) (hs : l ⊆ s) : l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hu
    have ha : a ∈ s := hs (by simp)
    have hne : s≠[] := by intro h; simp [h] at ha
    have hl : l.length ≤ (s.erase a).length := by
      apply ih hu.2
      intro b hb
      have he : b≠a := by rintro rfl; exact hu.1 hb
      exact (List.mem_erase_of_ne he).mpr (hs (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem ha] at hl
    rw [List.length_cons]
    have := List.length_pos_iff.mpr hne
    omega

theorem ajuste {k p q x y : Nat}
    (he : ∀ t, iterar k (x+2^k*(3^p*t))=iterar k (y+2^k*(3^q*t))) :
    Apto k p q x y := by
  have h0 : iterar k x=iterar k y := by simpa using he 0
  have h1 := he 1
  rw [trasladar,trasladar,h0,Nat.mul_one,Nat.mul_one,←Nat.pow_add,←Nat.pow_add] at h1
  have hp := Nat.add_left_cancel h1
  have := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hp)
  have := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hp.symm)
  exact ⟨h0,by omega⟩

theorem cubrir {h k l w p q x y : Nat} (hl : l≤k) (hw : w<2^l)
    (he : ∀ t, iterar (h+l) (x+2^h*(3^p*(w+2^l*t)))=
               iterar (h+l) (y+2^h*(3^q*(w+2^l*t)))) :
    2^(k-l) ≤ tras h k p q x y := by
  have aux (a b t : Nat) :
      a+2^h*(3^b*(w+2^l*t))=a+2^h*(3^b*w)+2^(h+l)*(3^b*t) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.pow_add, Nat.mul_left_comm (3^b) (2^l),Nat.mul_assoc,
      Nat.add_assoc]
  have hu : Apto (h+l) p q (x+2^h*(3^p*w)) (y+2^h*(3^q*w)) := by
    apply ajuste
    intro t
    rw [←aux,←aux,he]
  let vs := (List.range (2^(k-l))).map (fun i => w+2^l*i)
  have hv : vs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (show (List.range (2^(k-l))).Pairwise (· ≠ ·) from List.nodup_range)
    intro a b hn hh
    exact hn (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l) (Nat.add_left_cancel hh))
  rw [contar,List.countP_eq_length_filter,show 2^(k-l)=vs.length by simp [vs]]
  apply tamano hv
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  rw [List.mem_filter,List.mem_range,leer]
  refine ⟨?_,?_⟩
  · have ht := Nat.mul_le_mul_left (2^l) (Nat.succ_le_of_lt (List.mem_range.mp hi))
    rw [Nat.mul_succ,←Nat.pow_add,Nat.add_sub_of_le hl] at ht
    omega
  rw [Nat.mul_left_comm (3^p) (2^h),Nat.mul_left_comm (3^q) (2^h),aux,aux]
  have hm : Apto (h+l) p q (x+2^h*(3^p*w)+2^(h+l)*(3^p*i))
      (y+2^h*(3^q*w)+2^(h+l)*(3^q*i)) := by
    unfold Apto
    rw [trasladar,trasladar,Transporte.peso_correr,Transporte.peso_correr,
      ←Nat.mul_assoc (3^(peso _ _)),←Nat.mul_assoc (3^(peso _ _)),←Nat.pow_add,←Nat.pow_add,
      Nat.add_comm (peso _ _) p,Nat.add_comm (peso _ _) q,hu.1,hu.2]
    exact ⟨rfl,rfl⟩
  simpa only [Nat.add_assoc,Nat.add_sub_of_le hl] using conservacion hm (k-l)

def Muchos (p q x y : Nat) :=
  ∀ a, ∃ r, a≤r ∧ 2^(127*r) < tras (128*r) (128*r) p q x y

theorem abundancia {x y : Nat} (hx : Llega x) (hy : Llega y) (p q : Nat) :
    Muchos p q x y := by
  obtain ⟨L,H,he⟩ := continuaciones hx hy p q
  intro a
  let r := a+H+L+1
  obtain ⟨l,w,hl,hw,ht⟩ := he (128*r) (by unfold r; omega)
  refine ⟨r,by unfold r; omega,Nat.lt_of_lt_of_le ?_ (cubrir (k:=128*r) (by unfold r; omega) hw ht)⟩
  exact Nat.pow_lt_pow_right (by decide) (by unfold r; omega)

theorem pesos {p q x y : Nat} (hm : Muchos p q x y) (a : Nat) :
    ∃ r, a≤r ∧
      p+peso (128*r) x < q+peso (128*r) y + 14*r ∧
      q+peso (128*r) y < p+peso (128*r) x + 14*r := by
  obtain ⟨r,hr,he⟩ := hm a
  unfold tras at he
  refine ⟨r,hr,?_,?_⟩
  · rw [simetria] at he
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt he (recorte h))
  exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt he (recorte h))

theorem volver {p q x y b : Nat} (hm : Muchos p q (iterar b x) (iterar b y)) :
    Ambos x y := by
  intro a
  obtain ⟨r,hr,h1,h2⟩ := pesos hm (a+9*(b+p+q))
  have := Dirigir.peso_le b x
  have := Dirigir.peso_le b y
  refine ⟨b+128*r,by omega,?_⟩
  rw [InicioTernario.peso_suma,InicioTernario.peso_suma b _ x]
  omega

#print axioms cubrir
#print axioms abundancia
#print axioms pesos
#print axioms volver
end Extensiones
