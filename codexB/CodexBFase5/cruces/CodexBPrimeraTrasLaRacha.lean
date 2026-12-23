import CodexBCasillasElegidas

/- Codex B · La identidad de la mitad de TrasCorte fija la primera
   reunión si no la hubo hasta el último impar de la racha. -/
namespace CodexBPrimeraTrasLaRacha
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBVisita (Primera paso)
open CodexBRelojSinCota (vista sufijo)
open CodexBTestigoPrecio (unos)
open CodexBCincoDescartes (Descarta descarta)
attribute [local irreducible] T iterar peso
variable {j y x k : ℕ}
set_option maxHeartbeats 1500000

theorem extremo (w : peso j y=j) : 3^j*(y+1)=2^j*(iterar j y+1) := by
  induction j generalizing y with
  | zero => simp [iterar]
  | succ j ih =>
    rw [peso] at w
    have h := Cota.tope j (T y)
    have g : y%2=1 := by omega
    have v : 2*(T y+1)=3*(y+1) := by rw [T,ite_eq_right (by omega)];omega
    rw [iterar,pow_succ,pow_succ' 2,mul_assoc,←v,mul_assoc _ (2^j),←ih (y:=T y) (by omega)]
    ring

theorem impar (w : peso j y=j) : 2^j∣y+1 :=
  (Nat.Coprime.pow j j (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ⟨_,extremo w⟩

theorem altura (l : 0<j) (p : 2^j∣y+1) :
    iterar j y%3=2 ∧ 3*iterar (j-1) (y/2)+2=iterar j y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨n,h⟩ := p
  cases n with
  | zero => simp at h
  | succ t =>
    have a := (unos (i+1) t).1
    have b := (unos i t).1
    rw [←h,Nat.add_sub_cancel,pow_succ' 3,mul_assoc] at a
    have e : 0<2^i*(t+1) := by positivity
    rw [pow_succ',mul_assoc] at h
    rw [show 2^i*(t+1)-1=y/2 by omega] at b
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    omega

theorem mitad (l : 0<j) (p : 2^j∣y+1) (c : 4∣iterar j y) :
    iterar (j+2) y = iterar (j+1) (y/2) := by
  have h := (altura l p).2
  have e : j+1=(j-1)+2 := by omega
  rw [sumar j 2,e,sumar (j-1) 2]
  simp only [iterar,T]
  split_ifs <;> omega

theorem solo_par (l : 0<j) (p : 2^j∣y+1) (c : 4∣iterar j y)
    (u : y ≤ iterar (j+1) y) : vista y (j+1) ↔ vista y j := by
  refine ⟨?_,fun h=>sufijo h (by omega)⟩
  rintro ⟨x,v,m,d,e⟩
  cases d with
  | zero => rw [iterar] at e;omega
  | succ k =>
    have q := (altura l p).1
    rw [paso,paso] at e
    refine ⟨x,v,m,k,?_⟩
    rw [T,T] at e
    split_ifs at e <;> omega

theorem descarta_mitad (l : 0<j) (p : 2^j∣y+1) (c : 4∣iterar j y)
    (v : 2≤y) : Descarta y (y/2) ∧ vista y (j+2) := by
  have t := mitad l p c
  exact ⟨descarta (by omega) (by omega) ((CodexBIdentidad.shortcut _ _).mpr ⟨_,_,t⟩),
    ⟨y/2,by omega,by omega,j+1,t.symm⟩⟩

theorem fecha (l : 0<j) (p : 2^j∣y+1) (c : 4∣iterar j y)
    (u : y ≤ iterar (j+1) y) (v : 2≤y) :
    Primera y (j+2) ↔ ¬vista y j := by
  refine ⟨fun e=>e.2 _ (by omega),fun f=>⟨(descarta_mitad l p c v).2,?_⟩⟩
  exact fun _ h t=>f ((solo_par l p c u).mp (sufijo t (by omega)))

end CodexBPrimeraTrasLaRacha
#print axioms CodexBPrimeraTrasLaRacha.impar
#print axioms CodexBPrimeraTrasLaRacha.mitad
#print axioms CodexBPrimeraTrasLaRacha.solo_par
#print axioms CodexBPrimeraTrasLaRacha.fecha
