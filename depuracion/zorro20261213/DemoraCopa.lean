/- Criterio de espera en cualquier corte de terna. Los candidatos
   adelantados en peso no llegan por debajo de la altura necesaria. -/
import DosLados
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def SinVentaja (s q x h : Nat) : Prop :=
  ∀ k, 1≤k → k≤h-peso h x →
    let y := 3^(s-k)*q-1
    let d := peso h y-(peso h x+k)
    peso h x+k<peso h y → 3^d*(iterar h x+1)≤iterar h y+1

theorem quitaEspera {s q x h a k : Nat} (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (kl : 1≤k) (kh : k≤h-peso h x+1)
    (r : 2^a ∣ iterar h x+1) (v : SinVentaja s q x h)
    (f : iterar (h+a) (3^(s-k)*q-1)=iterar (h+a) x) :
    k≤h-peso h x ∧ iterar h (3^(s-k)*q-1)=iterar h x := by
  let y := 3^(s-k)*q-1
  have w : peso (h+a) x=peso h x+a := by rw [sumaPesos,pesoUnos r]
  have q1 : 0<q := by
    cases q with
    | zero => rw [Nat.mul_zero] at c; omega
    | succ => omega
  have hp := Nat.mul_pos (Nat.pow_pos (n:=s-k) (by decide : 0<3)) q1
  have t : y+1=3^(s-k)*q := by unfold y; omega
  change iterar (h+a) y=iterar (h+a) x at f
  have g := mismoPeso c t (by omega : h+a-peso (h+a) x<s) f
  have j := cantidad (h+a) y
  have kh1 : k≤h-peso h x := by omega
  rw [sumaPesos] at g
  have u := cantidad a (iterar h y)
  let d := peso h y-(peso h x+k)
  have p : a=peso a (iterar h y)+d := by unfold d; omega
  rw [Salidas.sumar,Salidas.sumar h a x] at f
  have z := compensar r f.symm p
  have q0 : iterar h y+1≤3^d*(iterar h x+1) := by
    have l := (errorAumentado a (iterar h y)).1
    obtain ⟨b,b1⟩ := r
    rw [f,unos b1,show 2^a*(3^a*b)=3^a*(iterar h x+1) by rw [b1]; ac_rfl,
        show 3^a=3^(peso a (iterar h y))*3^d by rw [←Nat.pow_add,←p],Nat.mul_assoc] at l
    exact Nat.le_of_mul_le_mul_left l (Nat.pow_pos (by decide))
  have d0 : d=0 := by
    by_cases e : peso h x+k<peso h y
    · have b : 3^d*(iterar h x+1)≤iterar h y+1 := v k kl kh1 e
      exact z.2 (Nat.le_antisymm b q0)
    · unfold d; omega
  simp only [d0,Nat.pow_zero,Nat.one_mul] at z q0
  exact ⟨kh1,by change iterar h y=iterar h x; omega⟩

theorem antesPar {n s q x h a z : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (r : iterar h x+1=2^a*(3*z)) (o : z%2=1)
    (g : Directa n (16+s+h+a+1)) :
    ∃ k, 1≤k ∧ k≤h-peso h x+1 ∧ (8≤k ∨ admite28 n (12-k)) ∧
      iterar (h+a) (3^(s-k)*q-1)=iterar (h+a) x := by
  have l := unos r
  rw [←Salidas.sumar,show 3^a*(3*z)=3*(3^a*z) by ac_rfl] at l
  have u : (3^a*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have t : 2*T (iterar (h+a) x)=iterar (h+a) x := by
    unfold T; split <;> omega
  have b : 2^a ∣ iterar h x+1 := ⟨3*z,r⟩
  have w : peso (h+a+1) x=peso h x+a := by
    rw [(ultimo (h+a) x).2,sumaPesos,pesoUnos b]
    omega
  have j : h+a+1-peso (h+a+1) x=h-peso h x+1 := by have := cantidad h x; omega
  rw [Nat.add_assoc (16+s+h),Nat.add_assoc (16+s),←Nat.add_assoc h] at g
  obtain ⟨k,kl,kh,ad,eq⟩ := (nivelesRatón p e c (by omega : 4*(h+a+1-peso (h+a+1) x)+17≤s)).mp g
  rw [j] at kh
  rw [(ultimo (h+a) _).1,(ultimo (h+a) x).1] at eq
  have y : iterar (h+a) (3^(s-k)*q-1)=iterar (h+a) x := by
    rcases marcha (iterar (h+a) (3^(s-k)*q-1)) with ⟨_,f⟩|⟨_,f⟩ <;> omega
  exact ⟨k,kl,kh,ad,y⟩

theorem sinDirectaEspera {n s q x h a z : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (r : iterar h x+1=2^a*(3*z)) (o : z%2=1)
    (v : SinVentaja s q x h) (no : ¬Directa n (16+s+h)) :
    ¬Directa n (16+s+h+a+1) := by
  intro g
  obtain ⟨k,kl,kh,ad,y⟩ := antesPar p e c hs r o g
  have b : 2^a ∣ iterar h x+1 := ⟨3*z,r⟩
  have d := quitaEspera c hs kl kh b v y
  exact no ((nivelesRatón p e c (by omega : 4*(h-peso h x)+17≤s)).mpr ⟨k,kl,d.1,ad,d.2⟩)

theorem minimoCopa {n s q x h a z : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (r : iterar h x+1=2^a*(3*z)) (o : z%2=1)
    (v : SinVentaja s q x h) (no : ¬Directa n (16+s+h))
    (l : Listo n (16+s+h) (peso (16+s+h) n+1) (2^a*z-1))
    (b : Listo n (16+s+h) (peso (16+s+h) n+3) (2^a*(9*z)-1))
    (i : Nat) : Directa n i ↔ 16+s+h+a+2≤i := by
  constructor
  · intro d
    apply Nat.le_of_not_gt
    intro lt
    have u := avanza d (16+s+h+a+1-i)
    rw [Nat.add_sub_of_le (by omega : i≤16+s+h+a+1)] at u
    exact sinDirectaEspera p e c hs r o v no u
  · intro d
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
    have f := unos e
    rw [←Salidas.sumar] at f
    have t : iterar (16+s+h) n+1=2^a*(3*z) := by
      rw [Salidas.sumar,show iterar (16+s) n=x by omega,r]
    exact avanza (dosListos o t rfl l b) k

#print axioms quitaEspera
#print axioms antesPar
#print axioms sinDirectaEspera
#print axioms minimoCopa
end RamaImpar
