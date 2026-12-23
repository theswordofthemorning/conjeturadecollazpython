import CodexBDosPosiciones

/- Codex B · El reloj para todos los residuos se reduce a J+1
   preguntas, una por cada peso posible de los primeros J bits.
   Se puede ahorrar la comprobación de los pesos intermedios. -/
namespace CodexBPerfilReloj
open Salidas Reinicios CodexBTrazo CodexBCorreccion CodexBResiduoTrazo
open CodexBRelojMixto CodexBRelojOptimo CodexBCubreReloj
variable {k d w n i j K J r p s a b : ℕ}

theorem relaja (h : Cubre k d w) (l : i≤k) (u : d≤j) : Cubre i j w := by
  intro a g
  obtain ⟨c,t,e⟩ := h a g
  exact ⟨c,alarga t u,e.of_dvd (Nat.pow_dvd_pow _ (by omega))⟩

theorem sube (h : Cubre (k+1) d w) (v : 0<w) : Cubre k (d+1) (w+1) := by
  have m : 1<modulo 1 k := by
    have := Nat.one_le_pow k 3 (by decide)
    unfold modulo
    norm_num
    omega
  have a : Todos 1 k 1 (1+d) (peso 1 1+w) :=
    (universal v m).mpr (by rw [show peso 1 1=1 by decide];exact h)
  rw [todas (by omega : 0<w+1) 1]
  intro y g
  obtain ⟨x,z,f,u⟩ := a y g
  have e : x ≡ 1 [MOD modulo 1 k] := Eq.trans f (Nat.mod_eq_of_lt m).symm
  rw [add_comm 1 d,show peso 1 1=1 by decide,add_comm 1 w] at u
  exact ⟨x,z,e.of_dvd (dvd_mul_left _ _),u⟩

theorem varias (h : Cubre (k+n) d w) (v : 0<w) : Cubre k (d+n) (w+n) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    rw [show k+(n+1)=k+1+n by omega] at h
    rw [←add_assoc,←add_assoc w]
    exact sube (ih h) (by omega)

theorem muestra (l : p≤J) (K : ℕ) : ∃ r<modulo J K, peso J r=p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨2^i*(2^p-1),?_,?_⟩
  · have u := cabe (J:=p) le_rfl K
    rw [modulo,add_comm p,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left u (by positivity)
  have f := (nulo i (x:=2^i*(2^p-1)) (y:=2^p-1)).mpr rfl
  rw [add_comm p,Cota.sumaPeso,f.1,f.2,unos,zero_add]

theorem perfil (v : 0<w) : Universal J K (J+d) (J+w) ↔
    ∀ p≤J, Cubre (K+p) d (w+(J-p)) := by
  constructor
  · intro h p t
    obtain ⟨r,l,e⟩ := muestra t K
    have g := h r l
    rw [show J+w=peso J r+(w+(J-p)) by omega] at g
    rw [←e] at *
    exact (universal (by omega) l).mp g
  intro h r l
  have u := cota J r
  rw [show J+w=peso J r+(w+(J-peso J r)) by omega]
  exact (universal (by omega) l).mpr (h _ u)

theorem basta (v : 0<w) (h : Cubre (K+J) d w)
    (q : Cubre (K+J-1) a w) (p : a+4*J≤d) : Universal J K (J+d) (J+w) := by
  apply (perfil v).mpr
  intro i l
  rcases l.eq_or_lt with e|e
  · simpa [e] using h
  have f := relaja q (show K+i≤K+J-1 by omega) le_rfl
  have u : Cubre (K+i) (a+4*(J-i)) (w+(J-i)) := by
    rw [todas (by omega : 0<w+(J-i)) 1]
    intro b m
    obtain ⟨z',t',r'⟩ := agrega m (J-i)
    obtain ⟨x',j',l',e''⟩ := (todas v 1).mp f z' t'
    exact ⟨x',j',l',junta e'' r'⟩
  exact relaja u le_rfl (by omega)

end CodexBPerfilReloj

#print axioms CodexBPerfilReloj.sube
#print axioms CodexBPerfilReloj.varias
#print axioms CodexBPerfilReloj.perfil
#print axioms CodexBPerfilReloj.basta

