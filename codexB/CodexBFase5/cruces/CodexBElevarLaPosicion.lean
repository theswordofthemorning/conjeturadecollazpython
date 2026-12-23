import CodexBCubrirSinDesfase

/- Codex B · La posición del último impar se eleva en la vuelta
   ternaria sin alterar su efecto módulo el factor coprimo q. -/
namespace CodexBElevarLaPosicion
open CodexBDosOrdenesUnPeso (fija)
open CodexBVentanaTernaria (largo periodo potencia)
variable {q k s Q i j z A : ℕ}
set_option maxHeartbeats 1400000

theorem periodo_auxiliar (l : 0<q) :
    ∃ k s, 0<s ∧ Nat.Coprime 3 s ∧ q.totient=3^k*s := by
  obtain ⟨k,v,h,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.totient_pos.mpr l).ne' 3 (by decide)
  have w := Nat.totient_pos.mpr l
  exact ⟨k,v,Nat.pos_of_ne_zero (by intro r;rw [f,r,mul_zero] at w;omega),
    (Nat.prime_three.coprime_iff_not_dvd).mpr h,f⟩

theorem levanta (o : Nat.Coprime 2 q) (b : 0<s) (c : Nat.Coprime 3 s)
    (f : q.totient=3^k*s) (d : k≤Q)
    (t : i<largo Q) (g : j = i%largo k) :
    ∃ v<largo Q*s, 2^v ≡ 2^i [MOD 3^(Q+1)] ∧ 2^v ≡ 2^j [MOD q] := by
  let a := i/largo k
  obtain ⟨m,h,r⟩ := fija b (c.pow_left (Q-k)) a 0
  obtain ⟨u,e⟩ : s∣3^(Q-k)*m+a := Nat.dvd_of_mod_eq_zero (by
    exact Eq.trans r (Nat.zero_mod _))
  let v := i+largo Q*m
  have l : v<largo Q*s := by
    have y := Nat.mul_le_mul_left (largo Q) h
    rw [Nat.mul_succ] at y
    unfold v;omega
  have H : i=j+largo k*a := by rw [g];exact (Nat.mod_add_div i _).symm
  have w : v=j+q.totient*(2*u) := by
    unfold v;rw [f]
    calc
      _=j+2*3^k*(3^(Q-k)*m+a) := by
        rw [H,show largo Q=largo k*3^(Q-k) by
          unfold largo;rw [mul_assoc,←pow_add,Nat.add_sub_of_le d]]
        unfold largo; ring
      _=_ := by rw [e];ring
  refine ⟨v,l,?_,?_⟩
  · unfold v
    rw [pow_add 2,pow_mul 2]
    have t := ((periodo Q).pow m).mul_left (2^i)
    rwa [one_pow,mul_one] at t
  rw [w,pow_add,pow_mul]
  have u := ((Nat.ModEq.pow_totient o).pow (2*u)).mul_left (2^j)
  rwa [one_pow,mul_one] at u

theorem compatible (o : Nat.Coprime 2 q) (v : Nat.Coprime 3 q)
    (b : 0<s) (c : Nat.Coprime 3 s) (f : q.totient=3^k*s) (d : k≤Q)
    (l : j<largo k) (u : 2^j ≡ z+3 [MOD 3^(k+1)])
    (r : 3*A+2^j ≡ z [MOD q]) (m : 3^k∣A+1)
    (p : z%3≠0) (a : 3*A≤z) :
    ∃ i<largo Q*s, 3*A+2^i ≡ z [MOD 3^(Q+1)*q] := by
  have n : (z-3*A)%3≠0 := by
    intro h
    apply p
    rw [show z=z-3*A+3*A from (Nat.sub_add_cancel a).symm,Nat.add_mul_mod_self_left,h]
  obtain ⟨i,t,e⟩ := potencia n Q
  have h : 3*A+2^i ≡ z [MOD 3^(Q+1)] := by
    have g := e.add_left (3*A)
    rwa [Nat.add_sub_of_le a] at g
  have w : 2^j ≡ 2^i [MOD 3^(k+1)] := by
    have g := (h.of_dvd (Nat.pow_dvd_pow 3 (Nat.succ_le_succ d))).symm.add_right 3
    have y : 3^(k+1)∣3*(A+1) := by rw [pow_succ'];exact Nat.mul_dvd_mul (dvd_refl _) m
    apply (u.trans g).trans
    rw [show 3*A+2^i+3=2^i+3*(A+1) by ring]
    obtain ⟨x,w⟩ := y
    rw [w];exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨z₁,g₁,g₂,g₃⟩ := levanta o b c f d t (CodexBCicloTernario.posicion w l)
  exact ⟨z₁,g₁,(Nat.modEq_and_modEq_iff_modEq_mul (v.pow_left _)).mp
    ⟨(g₂.add_left _).trans h,(g₃.add_left _).trans r⟩⟩

end CodexBElevarLaPosicion
#print axioms CodexBElevarLaPosicion.periodo_auxiliar
#print axioms CodexBElevarLaPosicion.levanta
#print axioms CodexBElevarLaPosicion.compatible
