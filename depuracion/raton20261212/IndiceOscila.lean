/- Con t fijo hay clases recurrentes con coste adicional arbitrariamente grande. -/
import IndiceLento
namespace FijoP
open SeparacionP PruebaM Salidas TresUnos SieteRelojes

theorem enteros (N : Nat) : Separados N (3^(2*N)) := by
  intro a b c e ha hb _ _ h
  have ht : 2^a*3^b≤3^(2*N) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) a)
      (Nat.pow_le_pow_right (by decide) ha)) (Nat.pow_le_pow_right (by decide) hb)
  have hl := Nat.mul_le_mul_right (3^(2*N)) (show 2^a*3^b+1≤2^c*3^e from h)
  rw [Nat.add_mul,Nat.one_mul] at hl
  rw [Nat.mul_succ]
  omega

set_option exponentiation.threshold 1200
set_option maxRecDepth 5000
theorem amplio (s : Nat) (hs : 815≤s) : 10*s+307≤2*2^s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction n with
  | zero => decide
  | succ n ih =>
    rw [←Nat.add_assoc,Nat.pow_succ]
    omega

set_option exponentiation.threshold 1200
theorem grande {s k t : Nat} (hs : 815≤s) (hk : k≤s+2) (ht : 0<t) :
    3^(2*(s+57+k+14))*(2^(s+57+k)*destino (Y 12) 7) <
      3^(s+57)*(27*9^12*Q s t) := by
  have hh : 8*s+300+2*(s+3)+1≤2*(2^s*t) :=
    Nat.le_trans (by have := amplio s hs; omega : 8*s+300+2*(s+3)+1≤2*2^s)
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht))
  have hq := PruebaM.grande hh (expansion s t)
  have h1 : destino (Y 12) 7≤3^100 := by decide
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (s+57+k)) h1
  have h3 := Nat.mul_le_mul_left (3^(2*(s+57+k+14))) h2
  rw [←Nat.pow_add,←Nat.pow_add] at h3
  exact Nat.lt_of_le_of_lt h3 (Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide) (by omega : 2*(s+57+k+14)+(s+57+k+100)<8*s+300+(s+3)))
    (Nat.le_trans hq (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<27*9^12))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))))

def Tarde (r t k : Nat) := ¬ PositivasP.Encuentro (punto r t) (tiempo r+k)

theorem retraso {r t k : Nat} (ht : t%2=1) (hk : 3≤k) (hr : k≤815+2*r+2)
    (hw : z r t%2^k=2^k-3 ∨ z r t%2^k=2^k-5) : Tarde r t k := by
  rintro ⟨d,i,j,hd,hu,hi,hj,he⟩
  have hl := grande (t:=t) (by omega : 815≤815+2*r) hr (by omega)
  rw [show 815+2*r+57=tiempo r by unfold tiempo; omega] at hl
  have hy := he
  rw [punto_y] at hy
  obtain ⟨hij,hp⟩ := separar (by decide) hu hi hj (enteros _) hl hy
  subst j
  rw [←punto_y] at hp
  have h := (traducir hd hu r t k).mp (prolongar hi he hp)
  have hg : 1≤grupo d := by unfold grupo; repeat' first | split | decide
  exact obstaculo hg hk hw h

#print axioms retraso


theorem demora {t : Nat} (ht : t%2=1) (l : Nat) :
    ∃ r, l≤r ∧ r<l+2^(l+1) ∧ ∀ j, Tarde (r+2^(l+1)*j) t (l+3) := by
  obtain ⟨a,ha,hu,he⟩ : ∃ a, l≤a ∧ a≤l+1 ∧ (z a t%8=3 ∨ z a t%8=5) := by
    rcases opuesta ht l with h|h
    · exact ⟨l,by omega,by omega,h⟩
    exact ⟨l+1,by omega,by omega,h⟩
  have h8 : 8≤2^(l+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤l+3)
  have hm : 2^(l+3)%8=0 := by rw [Nat.pow_add,show 2^3=8 by decide,Nat.mul_mod_left]
  obtain ⟨w,hw,hz,hl⟩ : ∃ w, w<2^(l+3) ∧ z a t%8=w%8 ∧
      (w=2^(l+3)-3 ∨ w=2^(l+3)-5) := by
    rcases he with h|h
    · exact ⟨2^(l+3)-5,by omega,by omega,Or.inr rfl⟩
    exact ⟨2^(l+3)-3,by omega,by omega,Or.inl rfl⟩
  obtain ⟨i,hi,h⟩ := clase (k:=l) (r:=a) (by omega) ht hw hz
  rw [Nat.pow_succ']
  refine ⟨a+2*i,by omega,by omega,fun j => retraso ht (by omega) (by omega) ?_⟩
  rw [show a+2*i+2*2^l*j=a+2*(i+2^l*j) by rw [Nat.mul_assoc,Nat.mul_add,Nat.add_assoc],h j]
  exact hl

#print axioms demora


def b (r t : Nat) := 56+2^(815+2*r+1)*t
def CitaZ (r t : Nat) :=
  let m := 815+2*r+43
  iterar m (Z (b r t))=iterar m (Z (b r t+4)) ∧
    ∀ i j, i<m → j<m → iterar i (Z (b r t))≠iterar j (Z (b r t+4))

def TardeZ (r t l : Nat) := ∀ i j, i≤815+2*r+3+(l+3) → j≤815+2*r+3+(l+3) →
    iterar i (Z (b r t))≠iterar j (Z (b r t+4))

theorem desde_z (r t i : Nat) :
    iterar (54+i) (punto r t)=iterar i (Z (b r t)) ∧
    iterar (54+i) (destino (punto r t) 1)=iterar i (Z (b r t+4)) := by
  rw [sumar,sumar 54 i (destino _ _)]
  exact ⟨congrArg (iterar i) (SeparacionP.traducir (815+2*r) t).1,
    congrArg (iterar i) (SeparacionP.traducir (815+2*r) t).2⟩

theorem cita_z {r t : Nat} (hc : Cita r t) : CitaZ r t := by
  obtain ⟨he,hn⟩ := hc
  rw [show tiempo r+40=54+(815+2*r+43) by unfold tiempo; omega,
    (desde_z _ _ _).1,(desde_z _ _ _).2] at he
  refine ⟨he,?_⟩
  intro i j hi hj
  rw [←(desde_z r t i).1,←(desde_z r t j).2]
  apply hn <;> unfold tiempo <;> omega

theorem tarde_z {r t l : Nat} (hc : Tarde r t (l+3)) : TardeZ r t l := by
  intro i j hi hj he
  rw [←(desde_z r t i).1,←(desde_z r t j).2] at he
  exact hc ⟨1,54+i,54+j,by decide,by decide,by unfold tiempo; omega,by unfold tiempo; omega,he⟩

theorem oscilacion {t : Nat} (ht : t%2=1) :
    (∃ r, r<2^38 ∧ ∀ j, CitaZ (r+2^38*j) t) ∧
    ∀ l, ∃ r, l≤r ∧ r<l+2^(l+1) ∧ ∀ j, TardeZ (r+2^(l+1)*j) t l := by
  obtain ⟨a,ha,h⟩ := pronto ht
  refine ⟨⟨a,ha,fun j => cita_z (h j)⟩,?_⟩
  intro l
  obtain ⟨r,hr,hu,hv⟩ := demora ht l
  exact ⟨r,hr,hu,fun j => tarde_z (hv j)⟩

#print axioms oscilacion
end FijoP
