/- Un solo bloque después de una potencia de dos, con todos sus miembros a la vez. -/
import UnBitRama
import IndiceFijo

namespace VerticePotencia
open Salidas TresUnos Copa FrecuenciaRama Dirigir

theorem dos_filas (x y p q : Nat) : ∃ k w, w<2^k ∧ ∀ t,
    iterar k (x+3^p*(w+2^k*t))=iterar k (y+3^q*(w+2^k*t)) := by
  have aux (a b u v : Nat) (hu : u≤v) :
      ∃ k w, w<2^k ∧ ∀ t,
        iterar k (a+3^u*(w+2^k*t))=iterar k (b+3^v*(w+2^k*t)) := by
    let g := v-u
    let r := b+3^g*a+3^g
    have hd : Cerca (2^r) (3^g) a b := by
      have := Nat.lt_two_pow_self (n:=r)
      unfold Cerca
      unfold r at *
      omega
    obtain ⟨k,w,_,hw,ht⟩ := dirigir g r a b (3^u) (by rw [Nat.pow_mod]; simp) hd
    rw [←Nat.pow_add,show g+u=v by unfold g; omega] at ht
    exact ⟨k,w,hw,ht⟩
  rcases Nat.le_total p q with h|h
  · exact aux _ _ _ _ h
  obtain ⟨k,w,hw,ht⟩ := aux y x q p h
  exact ⟨k,w,hw,fun t => (ht t).symm⟩

theorem prolongar_dos (x y p q m w : Nat) :
    ∃ k z, z<2^k ∧ ∀ t,
    let u := w+2^m*(z+2^k*t)
    iterar (m+k) (x+3^p*u)=iterar (m+k) (y+3^q*u) := by
  let a := x+3^p*w
  let b := y+3^q*w
  obtain ⟨k,z,hz,ht⟩ := dos_filas (iterar m a) (iterar m b) (peso m a+p) (peso m b+q)
  refine ⟨k,z,hz,fun t => ?_⟩
  have he (c d v : Nat) :
      iterar m (c+3^d*(w+2^m*v)) =
        iterar m (c+3^d*w)+3^(peso m (c+3^d*w)+d)*v := by
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^d) (2^m),trasladar,
      Nat.pow_add,Nat.mul_assoc]
  dsimp only
  rw [sumar,sumar m k (y+_),he,he]
  exact ht t

theorem simultaneo (a p : Nat → Nat) (b : Nat) (w : Nat) (hw : w<8) :
    ∃ m z, z<2^(m+3) ∧ z%8=w ∧ ∀ t i, i≤b →
      iterar (m+3) (a i+3^(p i)*(z+2^(m+3)*t))=
      iterar (m+3) (a 0+3^(p 0)*(z+2^(m+3)*t)) := by
  induction b with
  | zero =>
    refine ⟨0,w,hw,Nat.mod_eq_of_lt hw,fun t i hi => ?_⟩
    rw [show i=0 by omega]
  | succ b ih =>
    obtain ⟨m,z,hz,he,ht⟩ := ih
    obtain ⟨k,u,hu,hv⟩ := prolongar_dos (a (b+1)) (a 0) (p (b+1)) (p 0) (m+3) z
    refine ⟨m+k,z+2^(m+3)*u,?_,?_,fun t i hi => ?_⟩
    · have hh := Nat.mul_le_mul_left (2^(m+3)) (Nat.succ_le_of_lt hu)
      rw [Nat.mul_succ,←Nat.pow_add,show m+3+k=m+k+3 by omega] at hh
      omega
    · rw [Nat.pow_add,Nat.mul_comm (2^m),Nat.mul_assoc,Nat.add_mul_mod_self_left,he]
    rw [show m+k+3=m+3+k by omega,Nat.pow_add 2 (m+3),Nat.mul_assoc (2^(m+3)),
      Nat.add_assoc z,← Nat.mul_add]
    by_cases hj : i=b+1
    · rw [hj]; exact hv t
    rw [sumar,sumar (m+3) k (a 0+_),ht _ i (by omega)]

def Fijo (w : Nat → Nat) :=
  ∃ d, d<8 ∧ d%2=1 ∧ ∀ k, ∃ u, u%8=d ∧ ∀ h, k+4≤h → w h%2^(k+3)=u%2^(k+3)

theorem unos : Fijo (fun _ => 1) := by
  exact ⟨1,by decide,by decide,fun _ => ⟨1,rfl,fun _ _ => rfl⟩⟩

def cociente (h : Nat) := FijoP.Q (h-3) 1

theorem nueves : Fijo cociente := by
  refine ⟨5,by decide,by decide,fun k => ⟨FijoP.Q (k+1) 1,?_,fun h hh => ?_⟩⟩
  · rw [Nat.add_comm k 1,FijoP.fijo (s:=1) (k:=3) (by decide),FijoP.residuo]
  unfold cociente
  rw [show h-3=k+1+(h-(k+4)) by omega,FijoP.fijo (s:=k+1) (k:=k+3) (by omega)]

theorem plazo {x l k : Nat} (hl : l≤k) (y : Nat) (he : iterar l x=iterar l y) :
    iterar k x=iterar k y := by
  rw [← Nat.add_sub_of_le hl,sumar,sumar l _ y,he]

theorem llevar {x h j a c : Nat} (hi : ∃ i, i≤h ∧ iterar i x=1)
    (p : Nat) (hc : 9^j*c=a) :
    iterar (h+4*j) (x+2^(h+4*j)*(3^p*c)) =
      iterar h x+3^(peso h x+p)*a := by
  rw [girar hi,trasladar,←hc,Nat.pow_add]
  ac_rfl

theorem cota_conjunta (x : Nat → Nat) (b : Nat) (hx : ∀ i, i≤b → Llega (x i)) :
    ∃ h, ∀ i, i≤b → ∃ j, j≤h ∧ iterar j (x i)=1 := by
  induction b with
  | zero =>
    obtain ⟨h,he⟩ := hx 0 (by omega)
    refine ⟨h,fun i hi => ⟨h,Nat.le_refl _,?_⟩⟩
    rwa [show i=0 by omega]
  | succ b ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => hx i (by omega))
    obtain ⟨c,hc⟩ := hx (b+1) (by omega)
    refine ⟨a+c,fun i hi => ?_⟩
    by_cases he : i=b+1
    · exact ⟨c,by omega,by rwa [he]⟩
    obtain ⟨j,hj,hu⟩ := ha i (by omega)
    exact ⟨j,by omega,hu⟩

def bloque (x p w : Nat → Nat) (h k b : Nat) :=
  ∀ i, i≤b →
    iterar (h+k) (x i+2^h*(3^(p i)*w h))=iterar (h+k) (x 0+2^h*(3^(p 0)*w h))

theorem progresiones {x w : Nat → Nat} (hw : Fijo w) (p : Nat → Nat)
    (b : Nat) (hx : ∀ i, i≤b → Llega (x i)) :
    ∃ H m, ∀ t, bloque x p w (H+4*(2^m*t)) (m+3) b := by
  obtain ⟨h,hh⟩ := cota_conjunta x b hx
  obtain ⟨d,hd,ho,hw⟩ := hw
  obtain ⟨m,z,hz,he,ht⟩ := simultaneo (fun i => iterar h (x i)) (fun i => peso h (x i)+p i) b d hd
  obtain ⟨u,hu,hv⟩ := hw m
  have hodd : u%2=1 := by omega
  obtain ⟨i,v,_,hi⟩ := Banda.acotado (k:=m) hodd (hu.trans he.symm) hz
  refine ⟨h+4*(i+2^m*(m+4)),m,fun t => ?_⟩
  let j := i+2^m*(m+4+t)
  have hj : m+4≤h+4*j := by
    have := Nat.le_mul_of_pos_left (m+4+t) (Nat.two_pow_pos m)
    unfold j
    omega
  rw [show h+4*(i+2^m*(m+4))+4*(2^m*t)=h+4*j by unfold j; rw [Nat.mul_add (2^m) (m+4) t]; omega]
  have hu' : 9^j*w (h+4*j)%2^(m+3)=z := by
    rw [←Nat.mul_mod_mod, hv _ hj,Nat.mul_mod_mod,Banda.periodo u j m]
    have hper := Banda.periodo u i m
    unfold j
    rw [Nat.add_mul_mod_self_left,←hper,hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  let q := 9^j*w (h+4*j)/2^(m+3)
  have hq : 9^j*w (h+4*j)=z+2^(m+3)*q := by
    have := Nat.mod_add_div (9^j*w (h+4*j)) (2^(m+3))
    rw [hu'] at this
    exact this.symm
  intro a ha
  rw [sumar (h+4*j),sumar (h+4*j) _ (x 0+_),
    llevar (hh a ha) _ hq,llevar (hh 0 (by omega)) _ hq]
  exact ht q a ha

#print axioms simultaneo
#print axioms nueves
#print axioms progresiones
end VerticePotencia
