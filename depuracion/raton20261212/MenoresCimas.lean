/- Resolver todos los exponentes menores en las dos clases nuevas. -/
import CatorceCimas

namespace PodaM
open Salidas PruebaM TresUnos

def Nuevas (a : Nat) := a%2^31=684105279 ∨ a%2^31=1328278079

def cuenta (m : Nat) :=
  peso 33 (Retiro.potencia (2^33) (m/2)*3^(m%2)%2^33-1)

theorem peso_mod (l x : Nat) : peso l x=peso l (x%2^l) := by
  suffices h : ∀ v y : Nat, peso l (y+2^l*v)=peso l y by
    simpa only [Nat.mod_add_div] using h (x/2^l) (x%2^l)
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro v y
    have h := trasladar 1 y (2^l*v)
    have ht : T (y+2^(l+1)*v)=T y+2^l*(3^(y%2)*v) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^l)]
      simpa [peso,iterar] using h
    rw [peso,peso,ht,ih,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem cuenta_peso (c : Nat) : peso 33 (Z c)=cuenta (c%2^31) := by
  have hp : 3^c%2^33=Retiro.potencia (2^33) ((c%2^31)/2)*3^(c%2^31%2)%2^33 := by
    rw [Retiro.potencia_mod, Nat.mul_mod (9^_%_), Nat.mod_mod,←Nat.mul_mod]
    conv => lhs; rw [show c=2*(c/2)+c%2 by omega,Nat.pow_add,Nat.pow_mul]
    rw [show c%2^31/2=c/2%2^30 by omega,show c%2^31%2=c%2 by omega]
    exact Banda.periodo (3^(c%2)) (c/2) 30
  have ho : 3^c%2=1 := by rw [Nat.pow_mod]; simp
  have := suma_uno c
  unfold cuenta
  rw [← hp, peso_mod 33 (Z c),show Z c%2^33=3^c%2^33-1 by omega]

set_option maxHeartbeats 2000000 in
theorem tabla_pesos : ∀ m ∈ [684105279,1328278079], ∀ i : Fin 33,
    cuenta m+(i.val+1)=cuenta (m-(i.val+1)) → i.val+1=13 ∨ i.val+1=14 := by
  decide +kernel

theorem necesario_menor {a c : Nat} (hn : Nuevas a) (hc : c<a)
    (he : Corto c a 33) : c+13=a ∨ c+14=a := by
  unfold Nuevas at hn
  have ht : Corto a c 33 := by
    obtain ⟨i,j,hi,hj,hij⟩ := he
    exact ⟨j,i,hj,hi,hij.symm⟩
  have hd := distancia ht
  have hu := (cima_corta (by omega : 1≤c) (by omega : 33≤c) (d:=a-c)).mp
    (by rw [Nat.add_sub_of_le (by omega : c≤a)]; exact he)
  have hw := hu.2
  rw [Nat.add_sub_of_le (by omega : c≤a),cuenta_peso,cuenta_peso] at hw
  have hm : a%2^31 ∈ [684105279,1328278079] := by simp; exact hn
  have hf : a%2^31-(a-c-1+1)=c%2^31 := by omega
  have := tabla_pesos _ hm ⟨a-c-1,by omega⟩
  simp only [hf] at this
  omega


theorem par_dos {c : Nat} (ho : c%2=1) :
    iterar 2 (Z c)=iterar 2 (Z (c+1)) := by
  have hx := resto_cima ho
  have he := suma_uno c
  have hy := suma_uno (c+1)
  rw [Nat.pow_succ] at hy
  simp only [iterar,T]
  split <;> split <;> split <;> split <;> omega

theorem dos_cimas {a : Nat} (hn : Nuevas a) :
    (∀ c, c<a → ¬Corto c a 32) ∧
    (∀ c, c<a → (Corto c a 33 ↔ c+13=a ∨ c+14=a)) := by
  have hp := hn
  unfold Nuevas at hp
  have ho : a%2=1 := by omega
  have ha : 128≤a := by omega
  have h0 : Debuta a := by
    unfold Debuta
    simp
    omega
  obtain ⟨h32,h33⟩ := catorce (by omega : 39≤a) ho
  have hr (k : Nat) (hl : 2≤k) :
      iterar k (Z (a-14))=iterar k (Z (a-13)) := by
    have hh := congrArg (iterar (k-2)) (par_dos (by omega : (a-14)%2=1))
    rw [← sumar,← sumar,Nat.add_sub_of_le hl,show a-14+1=a-13 by omega] at hh
    exact hh
  constructor
  · intro c hc he
    have hl : Corto c a 33 := by
      obtain ⟨i,j,hi,hj,hij⟩ := he
      exact ⟨i,j,by omega,by omega,hij⟩
    rcases necesario_menor hn hc hl with h|h
    · have hh := (simultaneo (by omega : 2*32≤a-13) (c:=a)).mp
        (by rwa [show a-13=c by omega])
      rw [← hr 32 (by decide)] at hh
      exact h32 ⟨32,32,by decide,by decide,hh⟩
    rw [show c=a-14 by omega] at he
    exact h32 he
  intro c hc
  refine ⟨necesario_menor hn hc,?_⟩
  rintro (h|h)
  · have hh := (simultaneo (by omega : 2*33≤a-14) (c:=a)).mp (h33.mpr h0)
    rw [hr 33 (by decide),show a-13=c by omega] at hh
    exact ⟨33,33,by decide,by decide,hh⟩
  rw [show c=a-14 by omega]
  exact h33.mpr h0

#print axioms tabla_pesos
#print axioms dos_cimas
end PodaM
