/- La prueba de Omar en la familia de Mersenne, sin suponer Collatz. -/
import FranjaVeinte
namespace PruebaM
open Salidas Copa Fuego PuentesP Alturas

def M (b : Nat) := 2^b-1
def Z (b : Nat) := 3^b-1
def X (a : Nat) := 27*2^a-88

theorem unos (b : Nat) : huella b 1=(1,b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [huella,show U 1=1 by decide,ih]

theorem subida {b i : Nat} (hi : i≤b) : iterar i (M b)=3^i*2^(b-i)-1 := by
  apply Nat.eq_sub_of_add_eq
  apply datos (unos i)
  rw [←Nat.pow_add,Nat.add_sub_of_le hi]
  exact Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem cima (b : Nat) : iterar b (M b)=Z b := by
  simpa [Z] using subida (Nat.le_refl b)

theorem ocho {a : Nat} (ha : 8≤a) : iterar 8 (X a)=81*2^(a-8)-1 := by
  have hl : 88≤27*2^a := Nat.le_trans (by decide : 88≤27*2^8)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
  have hx : X a+88=2^8*(27*2^(a-8)) := by
    rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_sub_of_le ha]
    exact Nat.sub_add_cancel hl
  have he := datos (show huella 8 88=(1,1) by decide) _ _ hx
  exact Nat.eq_sub_of_add_eq (by omega : iterar 8 (X a)+1=81*2^(a-8))

theorem encuentro {a : Nat} (ha : 8≤a) : iterar 8 (X a)=iterar 4 (M (a-4)) := by
  rw [ocho ha,subida (by omega : 4≤a-4),Nat.sub_sub]

theorem cima88 {a : Nat} (ha : 8≤a) : iterar a (X a)=Z (a-4) := by
  calc
    _ = iterar (a-8) (iterar 8 (X a)) := by rw [←sumar,Nat.add_sub_of_le ha]
    _ = _ := by rw [encuentro ha,←sumar,show 4+(a-8)=a-4 by omega,cima]

def Mersenne := ∀ b, 0<b → Llega (M b)
def Cola := ∀ a, 8≤a → Llega (X a)
def Prueba := ∀ c, Primero (Nucleo 16180 (3^c))

theorem salida (b : Nat) : Llega (M b) ↔ Llega (Z b) := by
  rw [←cima,avanza]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem base : ∀ b : Fin 36, 0<b.val → iterar 304 (Z b.val) ∈ [1,2] := by
  decide +kernel

theorem inicial {b : Nat} (hp : 0<b) (hl : b<36) : Llega (Z b) := by
  apply (avanza _ 304).mp
  have h := base ⟨b,hl⟩ hp
  change iterar 304 (Z b) ∈ [1,2] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · exact ⟨0,h⟩
  · rw [h]; exact ⟨1,by decide⟩

theorem cola : Mersenne ↔ Cola := by
  constructor
  · intro h a ha
    exact (mismo_fin ⟨8,4,encuentro ha⟩).mpr (h _ (by omega))
  intro h b hb
  by_cases hl : b<4
  · exact (salida b).mpr (inicial hb (by omega))
  have hg := (mismo_fin ⟨8,4,encuentro (by omega : 8≤b+4)⟩).mp (h (b+4) (by omega))
  simpa using hg

theorem par (c : Nat) : Primero (Nucleo 16180 (3^c)) ↔ Junta (Z (32+c)) (Z (36+c)) := by
  unfold Nucleo
  rw [enlace (show Fila 16180 54 32 1 36 by decide +kernel) (Nat.pow_pos (by decide))]
  simp only [Z,Sitio,Nat.pow_add]

theorem criterio : Mersenne ↔ Prueba := by
  constructor
  · intro h c
    obtain ⟨i,hi⟩ := (salida (32+c)).mp (h _ (by omega))
    obtain ⟨j,hj⟩ := (salida (36+c)).mp (h _ (by omega))
    exact (par c).mpr ⟨i,j,hi.trans hj.symm⟩
  intro h b hb
  apply (salida b).mpr
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases hl : b<36
    · exact inicial hb hl
    have hh := (par (b-36)).mp (h (b-36))
    rw [show 32+(b-36)=b-4 by omega,show 36+(b-36)=b by omega] at hh
    exact (mismo_fin hh).mp (ih (b-4) (by omega) (by omega))

#print axioms cima
#print axioms encuentro
#print axioms cima88
#print axioms cola
#print axioms criterio

def Nueves := ∀ n, Primero (Nucleo 16180 (9^n))

theorem impar (n : Nat) : Junta (Z (2*n+1)) (Z (2*n+2)) := by
  unfold Z
  rw [show 2*n+2=2*n+1+1 by omega,show 3^(2*n+1+1)=3*3^(2*n+1) from Nat.pow_succ']
  apply SaltoTrece.pareja
  rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod]
  simp

theorem nueves : Mersenne ↔ Nueves := by
  rw [criterio]
  constructor
  · intro h n
    simpa [Nat.pow_mul] using h (2*n)
  intro h c
  have paridad (n : Nat) : Junta (Z (32+2*n)) (Z (36+2*n)) := by
    apply (par (2*n)).mp
    simpa [Nat.pow_mul] using h n
  apply (par c).mpr
  rcases (show (∃ n, c=2*n) ∨ (∃ n, c=2*n+1) by
    by_cases he : c%2=0
    · exact Or.inl ⟨c/2,by omega⟩
    · exact Or.inr ⟨c/2,by omega⟩) with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact paridad n
  have h1 := impar (16+n)
  have h2 := impar (18+n)
  rw [show 2*(16+n)+1=32+(2*n+1) by omega,show 2*(16+n)+2=32+2*(n+1) by omega] at h1
  rw [show 2*(18+n)+1=36+(2*n+1) by omega,show 2*(18+n)+2=36+2*(n+1) by omega] at h2
  exact (tramo h1 h2).mpr (paridad (n+1))

#print axioms impar
#print axioms nueves

theorem impares_solo (n : Nat) : Junta (M (2*n+1)) (M (2*n+2)) :=
  (tramo ⟨_,0,cima _⟩ ⟨_,0,cima _⟩).mpr (impar n)

#print axioms impares_solo
end PruebaM
