import ImparesSocio
import PuenteFases

/- Se separan los dos extremos de un socio que llega dentro de una racha.
   B es la potencia de tres impuesta. H es el paso del origen.
   P es el número de pasos que da de más el socio. -/
namespace ImparesSocio
open Salidas Reinicios Cota
variable {H B P L j m x a v z q r t s k u M X : ℕ}

def Encuentro (B H P x m : ℕ) : Prop :=
  0 < m ∧ m < x ∧ 3^B ∣ x ∧ 2^H ∣ x+1 ∧ iterar (P+H) m = iterar H x

def Centro (B H L r s : ℕ) : Prop :=
  0 < r ∧ 0 < s ∧ peso L r = B+s ∧ iterar L r < 3^s ∧
    PuenteFases.referencia H (3^s-iterar L r) = 1 ∧
    PuenteFases.peso H (3^s-iterar L r) + s = H

def Posible (B H P : ℕ) :=
  ∃ L r s, Centro B H L r s ∧ L ≤ P ∧ 2^P < 3^(B+(P-L))

theorem misma_paridad (h : z+M=2^H*v) :
    peso H z = PuenteFases.peso H M := by
  induction H generalizing z M v with
  | zero => rfl
  | succ H ih =>
    rw [pow_succ',mul_assoc] at h
    have d : z%2=M%2 := by omega
    have e : T z + PuenteFases.F M = 2^H*(3^(M%2)*v) := by
      rw [mul_left_comm]
      unfold T PuenteFases.F
      rcases Nat.mod_two_eq_zero_or_one M with a|a <;> rw [d,a] <;> simp <;> omega
    rw [peso,PuenteFases.peso,d,ih e,add_comm]

theorem tramo (h : k ≤ peso P m) :
    ∃ t L, P=t+L ∧ peso L (iterar t m)=k := by
  induction P generalizing m with
  | zero =>
    simp [peso] at h
    exact ⟨0,0,rfl,h.symm⟩
  | succ p ih =>
    by_cases a : k ≤ peso p (T m)
    · obtain ⟨t,L,he,hw⟩ := ih a
      exact ⟨t+1,L,by omega,hw⟩
    · rw [peso] at h
      exact ⟨0,p+1,by simp,by rw [iterar,peso];omega⟩

theorem retiro (e : iterar L a=3^peso L a*X+u) :
    ∃ r, a=r+2^L*X ∧ peso L r=peso L a ∧ iterar L r=u := by
  have lo : 2^L*X ≤ a := by
    by_contra! h
    have d := compacto h
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le lo
  rw [add_comm] at hr
  have w : peso L a=peso L r := hr.symm ▸ (alzar L r X).2
  have y : iterar L a = iterar L r + 3^peso L r*X := by
    rw [hr,(alzar L r X).1]
  rw [y,w] at e
  exact ⟨r,hr,w.symm,by omega⟩

theorem no_cero (h : 0<peso L r) : 0<r := by
  by_contra! a
  have z := multiplos L 0
  simp only [mul_zero] at z
  rw [Nat.eq_zero_of_le_zero a,z] at h
  omega

theorem arranque (hm : m<3^B*X) (ha : 2^L*X ≤ iterar t m) :
    2^(t+L) < 3^(B+t) := by
  have h := altos t m
  have b : 3^peso t m ≤ 3^t := Nat.pow_le_pow_right (by decide) (tope _ _)
  rw [pow_add,pow_add]
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    _ = 2^t*(2^L*X) := mul_assoc _ _ _
    _ < 2^t*(iterar t m+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 3^t*m+3^t := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)
    _ = 3^t*(m+1) := by ring
    _ ≤ 3^t*(3^B*X) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

theorem particion (hB : 0<B) (he : Encuentro B H P x m) :
    ∃ L r s X t, Centro B H L r s ∧ P=t+L ∧ x=3^B*X ∧
      iterar t m = r+2^L*X ∧ 2^(t+L) < 3^(B+t) := by
  obtain ⟨_,hm,hx,hh,e⟩ := he
  have w := barrera hh hx hm e
  obtain ⟨X,rfl⟩ := hx
  obtain ⟨v,hv⟩ := hh
  rw [sumaPeso] at w
  rw [Salidas.sumar] at e
  let z := iterar P m
  let s := H-peso H z
  have hs : peso H z+s=H := Nat.add_sub_of_le (tope _ _)
  change H+B < peso P m + peso H z at w
  have f : B+s ≤ peso P m := by omega
  obtain ⟨t,L,hp,hw⟩ := tramo f
  have g : 3^s*(3^B*X) ≤ z ∧ z<3^s*(3^B*X+1) := intervalo hv e
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le g.1
  have gu : u<3^s := by rw [mul_add,mul_one] at g; omega
  have a : iterar L (iterar t m)=3^peso L (iterar t m)*X+u := by
    rw [←Salidas.sumar,←hp,hw,pow_add, mul_comm (3^B),mul_assoc]
    exact hu
  obtain ⟨r,hr,hz,hy⟩ := retiro a
  rw [hw] at hz
  have hpos := no_cero (r:=r) (L:=L) (by omega)
  have hypos := BasesPadres.positivo L r hpos
  have pos : 0<s := by
    by_contra! hb
    rw [Nat.eq_zero_of_le_zero hb,pow_zero] at gu
    omega
  have eq : z+(3^s-u) = 2^H*(3^s*v) := by
    rw [mul_left_comm,←hv,hu,mul_add,mul_one]
    omega
  have hwf := misma_paridad eq
  have hf : PuenteFases.referencia H (3^s-u)=1 := by
    have g' := PuenteFases.traslado H z (3^s-u) (3^s*v) (by omega) eq
    rw [←hwf,←mul_assoc,←pow_add,hs] at g'
    change iterar H z = _ at e
    rw [e,←racha hv] at g'
    omega
  refine ⟨L,r,s,X,t,⟨hpos,pos,hz,?_,?_,?_⟩,hp,rfl,hr,?_⟩
  · rwa [hy]
  · rwa [hy]
  · rw [hy,←hwf,hs]
  · exact arranque hm (t:=t) (by omega)

theorem necesario (hB : 0<B) (he : Encuentro B H P x m) : Posible B H P := by
  obtain ⟨L,r,s,X,t,c,e,_,_,a⟩ := particion hB he
  exact ⟨L,r,s,c,by omega,by rwa [e,Nat.add_sub_cancel]⟩

theorem acotado (he : Centro B H L r s) : r*3^B<2^L := by
  obtain ⟨_,_,hw,hu,_,_⟩ := he
  have c := BasesPadres.cota L r
  rw [hw,pow_add] at c
  apply Nat.lt_of_mul_lt_mul_right (a:=3^s)
  calc
    _ = 3^B * 3^s * r := by ring
    _ ≤ 2^L*iterar L r := c
    _ < _ := Nat.mul_lt_mul_of_pos_left hu (by positivity)

end ImparesSocio
#print axioms ImparesSocio.necesario
#print axioms ImparesSocio.acotado
