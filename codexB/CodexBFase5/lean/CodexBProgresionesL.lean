import CodexBDespuesCima
import CodexBPadresCaja

/- Codex B · En cada progresión mixta de impares admisibles hay
   vueltas finitas de L de cualquier clase de reunión existente. -/
namespace CodexBProgresionesL
open Salidas Reinicios CodexBFila CodexBRecorrido CodexBRayo
open CodexBRegreso CodexBPasoTernario CodexBDespuesCima IgualdadIdentitaria
open CodexBPadresCaja CodexBRamasCaja
variable {a K J u m x y b N M s C : ℕ}

theorem grande (p : a%3≠0) (q : u%3≠0) (K N : ℕ) :
    ∃ i v, N<v ∧ 2^i*u=a+3^K*v := by
  obtain ⟨i,v,w,f⟩ := ajusta p q (a+3^K*N) K
  refine ⟨i,v,?_,f⟩
  by_contra! g
  have l := Nat.mul_le_mul_left (3^K) g
  have h := Nat.lt_pow_self (n:=i) (a:=2) (by decide)
  have t := Nat.le_mul_of_pos_right (2^i) (show 0<u by omega)
  omega

theorem mixta (p : Admite a) (g : 0<J) (l : 0<K) (r : Raices.Minimo m) (N : ℕ) :
    ∃ t d, N<t ∧
      let x := a+2^J*3^K*t
      m<x ∧ Admite x ∧ Identicos m x ∧ iterar (J+d) x=T m ∧ Vuelve x := by
  have h : iterar J a%3≠0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
    exact CodexBVisita.trito p.1 j
  obtain ⟨i,v,t,f⟩ := grande h (siguiente r).2 (peso J a+K) (N+m)
  let x := a+2^J*3^K*v
  have e : iterar (J+i) x=T m := by
    unfold x
    rw [sumar,mul_assoc,(alzar _ _ _).1,←mul_assoc,←pow_add,←f,CodexBPasoTernario.baja]
  have z := Nat.le_mul_of_pos_left v (show 0<2^J*3^K by positivity)
  have y : m<x := by unfold x;omega
  have q : Admite x := by
    have u : 2∣2^J*3^K*v :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ g.ne') _) _
    have k : 3∣2^J*3^K*v :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ l.ne') _) _
    unfold Admite at p
    unfold Admite x
    omega
  exact ⟨v,i,by omega,y,q,(CodexBIdentidad.shortcut m x).mpr ⟨1,J+i,e.symm⟩,
    e,vuelve_hasta r q y e⟩

theorem cualquier_clase (p : Admite a) (g : 0<J) (l : 0<K) (w : 0<u) (N : ℕ) :
    ∃ t, N<t ∧ Identicos u (a+2^J*3^K*t) ∧ Vuelve (a+2^J*3^K*t) := by
  obtain ⟨m,r,h,_⟩ := Raices.existe w
  obtain ⟨t,_,f,_,_,e,_,j⟩ := mixta p g l r N
  exact ⟨t,f,identicos_trans h e,j⟩

/-- El reloj del socio se fija antes de elegir la clase. -/
theorem separado_en_cada_clase (p : Admite a) (w : 11≤peso 16 a)
    (r : RelojPar.reserva a) (hc : 65536≤C) (t : 8*M≤C) (n : 2*C≤s)
    (q : 4*C*(a+32)≤K) :
    ∃ A i, a<A ∧ i≤12*(K+1)+4 ∧
      (∀ j, let x := A+2^(16+s)*3^(K+espera K)*j
            x%589824=a%589824 ∧ Separado x C M i) ∧
      (∀ u, 0<u → ∀ N, ∃ j, N<j ∧
        let x := A+2^(16+s)*3^(K+espera K)*j
        Identicos u x ∧ Vuelve x) := by
  obtain ⟨A,i,g,d,h⟩ := CodexBPadresCaja.progresion p w r hc t n q
  have e := (h 0).2.2.1
  simp only [mul_zero,add_zero] at e
  refine ⟨A,i,g,d,h,?_⟩
  intro u l N
  exact cualquier_clase e (by omega) (by unfold espera;omega) l N

end CodexBProgresionesL

#print axioms CodexBProgresionesL.mixta
#print axioms CodexBProgresionesL.cualquier_clase
#print axioms CodexBProgresionesL.separado_en_cada_clase
