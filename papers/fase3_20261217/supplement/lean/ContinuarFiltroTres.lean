/- Pasados veinte pasos, basta el índice binario para el argumento
   de intervalo. El resto ternario sólo interviene en la criba inicial. -/
import IntervaloVisitantes
import PeriodoFiltroTres
import SieteIzquierda
namespace ContinuarFiltroTres
open Salidas TresUnos ProgresionesVisitante IntervaloVisitantes CribaIzquierda
open SelectorTres FiltroTres

theorem pesoTrasladado (i a t : Nat) : peso i (a+2^i*t)=peso i a := by
  induction i generalizing a t with
  | zero => rfl
  | succ i ih =>
    have e : (a+2^(i+1)*t)%2=a%2 := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have z : T (a+2^(i+1)*t)=T a+2^i*(3^(a%2)*t) := by
      unfold T
      rw [e,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^i) (3^_)]
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> simp <;> omega
    rw [peso,peso,e,z,ih]

theorem ceros {i a : Nat} (h : peso i a=0) : a=2^i*iterar i a := by
  induction i generalizing a with
  | zero => simp [iterar]
  | succ i ih =>
    rw [peso] at h
    have f : T a=2^i*iterar i (T a) := ih (by omega)
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,← f]
    unfold T; split <;> omega

theorem porResto {n r k : Nat} (p : k%2^n=r) :
    peso n (9*k+2)=peso n (9*r+2) := by
  have a : 9*k+2=9*r+2+2^n*(9*(k/2^n)) := by
    rw [Nat.mul_left_comm (2^n)]
    have g := Nat.mod_add_div k (2^n)
    omega
  rw [a,pesoTrasladado]

theorem cota {n r k : Nat} (p : k%2^n=r) (g : n≤20) (t : 5≤peso n (9*r+2)) :
    5≤peso 20 (9*k+2) := by
  obtain ⟨u,q⟩ := Nat.exists_eq_add_of_le g
  have w := EntradaDirecta.sumarPeso n u (9*k+2)
  rw [← q,porResto p] at w
  omega

theorem cinco {k : Nat} (p : 0<k) (h : ¬Visita k 20) : 5≤peso 20 (9*k+2) := by
  rcases criba p (Nat.le_refl 20) with f|((g|g|g|g|g|g)|g)
  · contradiction
  · exact cota (n:=6) (r:=21) g (by decide) (by decide +kernel)
  · exact cota (n:=9) (r:=303) g (by decide) (by decide +kernel)
  · exact cota (n:=11) (r:=682) g (by decide) (by decide +kernel)
  · exact cota (n:=14) (r:=4247) g (by decide) (by decide +kernel)
  · exact cota (n:=17) (r:=131070) g (by decide) (by decide +kernel)
  · exact cota (n:=19) (r:=233015) g (by decide) (by decide +kernel)
  have y := porResto (n:=6) (r:=63) g
  rw [show peso 6 (9*63+2)=4 by decide] at y
  have w := EntradaDirecta.sumarPeso 6 14 (9*k+2)
  rw [show 6+14=20 by decide,y] at w
  by_cases t : 5≤peso 20 (9*k+2)
  · exact t
  have a := EntradaDirecta.sumarPeso 6 8 (iterar 6 (9*k+2))
  rw [show 6+8=14 by decide] at a
  have e := ceros (i:=6) (a:=iterar 6 (9*k+2)) (by omega)
  rw [← sumar] at e
  let v := iterar 12 (9*k+2)
  have j : 9*(81*(k/64)+80)+2=64*v := by
    rw [← (SieteIzquierda.parComun (k/64)).1, show 64*(k/64)+63=k by omega]
    exact e
  exact False.elim (h ⟨v/9,12,by omega,by decide,Or.inl
    (show v=9*(v/9)+2 by omega)⟩)

theorem temprano {k H : Nat} (b : 20≤H) (h : ¬ContactoX k H 3) : ¬ContactoX k 20 3 := by
  rintro ⟨i,e,t⟩
  exact h ⟨i,by omega,t⟩

theorem corte {k H : Nat} (h : ¬ContactoX k H 3) : Ausente 9 2 k 20 H 3 :=
  fun i _ a e => h ⟨i,a,e⟩

theorem prolongar {k H u v : Nat} (p : 0<k) (b : 20≤H) (w : u≤v)
    (a : ¬ContactoX k H 3) (f : ¬ContactoX (k+2^H*v) H 3) :
    ¬ContactoX (k+2^H*u) H 3 ↔ permitido (k+2^H*u)=true := by
  have pos : 0<k+2^H*u := by omega
  have y := temprano b a
  have r := ((FiltroTres.caracterizacion p).mp y).2
  have t : ¬Visita k 20 := by
    rintro ⟨m,i,h,z,s⟩
    exact y ⟨i,z,m,_,0,h,s,by decide,rfl⟩
  have g : 81*3^3 ∣ 9*3^(peso 20 (9*k+2))*1 := by
    rw [Nat.mul_one,show 81*3^3=9*3^5 by decide]
    exact Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 3 (cinco p t))
  have s := intervalo (M:=9) (B:=2) (k:=k) (H:=H) (J:=3) (L:=20) (D:=1) w g
  rw [Nat.mul_one] at s
  have l := s (corte a) (corte f)
  constructor
  · exact fun h => condicion (temprano b h)
  intro e
  have d : (k+2^H*u)%2^20=k%2^20 := by
    have m := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 b) u
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd m,Nat.add_zero,Nat.mod_mod]
  have z := (FiltroTres.caracterizacion pos).mpr ⟨e,by rw [d];exact r⟩
  rintro ⟨i,j,o⟩
  by_cases c : i≤20
  · exact z ⟨i,c,o⟩
  exact l i (by omega) j o

#print axioms cinco
#print axioms prolongar
end ContinuarFiltroTres
