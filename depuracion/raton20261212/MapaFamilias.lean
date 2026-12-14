/- Mapa de las 96 familias, con T abreviado. La tabla se genera con mapa_familias.py. -/
import ReduccionTres

namespace MapaFamilias
open Salidas Copa TresUnos

def familia (r k : Nat) := r + 96*k

theorem particion (n : Nat) (hn : 0 < n) :
    ∃ r k, 1 ≤ r ∧ r ≤ 96 ∧ n = familia r k ∧
      ∀ a b, 1 ≤ a → a ≤ 96 → n = familia a b → a = r ∧ b = k := by
  refine ⟨(n-1)%96+1, (n-1)/96, ?_⟩
  unfold familia
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro a b h1 h2 h
  omega

def Cubre (r D : Nat) : Prop :=
  ∀ y, y % 3 ≠ 0 → ∃ k j, j ≤ D ∧ iterar j (familia r k) = y

inductive Tabla where
  | hoja (k j : Nat)
  | nodo (a b c : Tabla)

def verifica (r D : Nat) : Tabla → Nat → Nat → Bool
  | .hoja k j, y, d =>
    decide (5 ≤ j ∧ j ≤ D ∧ iterar j (familia r k) = y ∧ peso j (familia r k)+1 = d)
  | .nodo a b c, y, d =>
    verifica r D a y (d+1) && verifica r D b (y+3^d) (d+1) &&
      verifica r D c (y+2*3^d) (d+1)

theorem rama (y d t i : Nat) (h : t%3 = i) :
    y+i*3^d + 3^(d+1)*(t/3) = y + 3^d*t := by
  rw [Nat.pow_succ, Nat.mul_assoc (3^d), Nat.add_assoc, Nat.mul_comm i,
      ← Nat.mul_add, show i+3*(t/3) = t by omega]

theorem correcto (r D : Nat) (a : Tabla) (y d t : Nat) (h : verifica r D a y d = true) :
    ∃ k j, j ≤ D ∧ iterar j (familia r k) = y+3^d*t := by
  induction a generalizing y d t with
  | hoja k j =>
    simp only [verifica, decide_eq_true_eq] at h
    obtain ⟨hj, hd, ht, hp⟩ := h
    refine ⟨k+2^(j-5)*t,j,hd,?_⟩
    have e : familia r (k+2^(j-5)*t) = familia r k + 2^j*(3*t) := by
      have he : 2^j = 2^5*2^(j-5) := by rw [← Nat.pow_add, show 5+(j-5)=j by omega]
      unfold familia
      rw [he, Nat.mul_add, Nat.mul_assoc (2^5), Nat.mul_left_comm (2^_) 3]
      omega
    rw [e, trasladar, ht, ← hp, Nat.pow_succ, Nat.mul_assoc]
  | nodo a b c ia ib ic =>
    simp only [verifica, Bool.and_eq_true] at h
    by_cases ht : t%3=0
    · rw [← rama y d t 0 ht, Nat.zero_mul, Nat.add_zero]
      exact ia _ _ _ h.1.1
    by_cases hu : t%3=1
    · rw [← rama y d t 1 hu, Nat.one_mul]
      exact ib _ _ _ h.1.2
    rw [← rama y d t 2 (by omega)]
    exact ic _ _ _ h.2

theorem cubre (r D : Nat) (a b : Tabla)
    (ha : verifica r D a 1 1 = true) (hb : verifica r D b 2 1 = true) :
    Cubre r D := by
  intro y hy
  by_cases h : y%3=1
  · have hu := correcto r D a 1 1 (y/3) ha
    rwa [show 1+3^1*(y/3)=y by omega] at hu
  · have hu := correcto r D b 2 1 (y/3) hb
    rwa [show 2+3^1*(y/3)=y by omega] at hu

theorem entrada (n : Nat) (hn : 0 < n) : ∃ i, iterar i n % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨i,hi⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨i+1, by rw [iterar, paso (n/2) (by omega)]; exact hi⟩
    · exact ⟨1, by simp only [iterar, T]; split <;> omega⟩

def Mapa : Prop := ∀ r, 1 ≤ r → r ≤ 96 → Cubre r 35

theorem simultaneo (mapa : Mapa) (n : Nat) (hn : 0 < n) :
    ∃ i, ∀ r, 1 ≤ r → r ≤ 96 →
      ∃ k j, j ≤ 35 ∧ iterar j (familia r k) = iterar i n := by
  obtain ⟨i,hi⟩ := entrada n hn
  exact ⟨i,fun r hr hs => mapa r hr hs _ hi⟩

def Vecinos (r : Nat) : Prop := ∀ k, Junta (familia r (k+1)) (familia r k)
def Ancla (r : Nat) : Prop := ∀ k, Junta (familia r k) r
def Collatz : Prop := ∀ n, 0 < n → Llega n

theorem primeros (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) : Llega r := by
  have h : ∀ i : Fin 96, iterar 73 (i.val+1) = 1 ∨ iterar 74 (i.val+1) = 1 := by
    decide +kernel
  have ha := h ⟨r-1,by omega⟩
  simp only [show r-1+1 = r by omega] at ha
  rcases ha with he|he
  · exact ⟨73,he⟩
  · exact ⟨74,he⟩

theorem de_vecinos (r : Nat) (v : Vecinos r) : Ancla r := by
  intro k
  induction k with
  | zero => exact ⟨0,0,rfl⟩
  | succ k ih => exact trans (v k) ih

theorem de_ancla (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) (mapa : Mapa)
    (a : Ancla r) : Collatz := by
  intro n hn
  obtain ⟨i,h⟩ := simultaneo mapa n hn
  obtain ⟨k,j,_,hj⟩ := h r hr hs
  exact (mismo_fin (trans (x:=n) (y:=familia r k) ⟨i,j,hj.symm⟩ (a k))).mpr (primeros r hr hs)

theorem criterio (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) (mapa : Mapa) :
    Collatz ↔ Vecinos r := by
  constructor
  · intro h k
    obtain ⟨i,hi⟩ := h (familia r (k+1)) (by unfold familia; omega)
    obtain ⟨j,hj⟩ := h (familia r k) (by unfold familia; omega)
    exact ⟨i,j,hi.trans hj.symm⟩
  · exact fun v => de_ancla r hr hs mapa (de_vecinos r v)

end MapaFamilias
#print axioms MapaFamilias.particion
#print axioms MapaFamilias.criterio
