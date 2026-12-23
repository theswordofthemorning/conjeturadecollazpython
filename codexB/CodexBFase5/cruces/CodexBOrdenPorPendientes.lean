import CodexBDilatacionDeUnGrupo

/- Codex B · El cruce que se conocía con dos plazos de nueve
   se extiende a cualquier longitud. El tamaño del viajero en
   una V común se compara usando sólo potencias de dos y tres. -/
namespace CodexBOrdenPorPendientes
open CodexBTextoDeUves CodexBAlturaDeUnGrupo CodexBPerfilDeUnGrupo
open CodexBFilasDeLectura (total)
open CodexBSignoDeLasRamas (factor igual_factor)
open CodexBDilatacionDeUnGrupo (salto balance compara posicion)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {z x y h a b i j : ℕ} {L K : List Pieza}

theorem crecimiento (t : tope h z) (p : lee L x z) (q : lee K y z) (u : x<y) :
    salto h L≤salto h K := by
  by_contra! g
  have l := (compara t p q y).mp u
  have f := Nat.mul_le_mul_right y g
  rw [Nat.succ_mul] at f
  unfold posicion at l
  omega

theorem producto (t : tope h z) (p : lee L x z) (K : List Pieza) :
    (3^total K*3^total L)*salto h L=factor K L*D h := by
  rw [mul_assoc,balance t p,factor];ring

theorem distinto (l : i<j) : 2^i*3^a≠2^j*3^b := by
  obtain ⟨n,g⟩ := Nat.exists_eq_add_of_le l
  rw [g,show i.succ+n=i+(1+n) by omega,pow_add,mul_assoc]
  intro e
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) e
  have o : Odd (3^a) := (by decide : Odd (3:ℕ)).pow
  have t : 2∣3^a := h.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : 1+n≠0)) _
  exact o.not_two_dvd_nat t

theorem igualdad (p : lee L x z) (q : lee K y z) (h : factor K L=factor L K) : x=y := by
  rw [factor,factor] at h
  rcases lt_trichotomy (14*largo L) (14*largo K) with l|l|l
  · exact (distinto l h).elim
  · exact (CodexBExtremosUnicos.ultima_V (by omega) p q rfl).2
  exact (distinto l h.symm).elim

theorem orden (p : lee L x z) (q : lee K y z) (u : x<y) : factor K L<factor L K := by
  have t := logaritmo z
  have m := crecimiento t p q u
  have l := Nat.mul_le_mul_left (3^total K*3^total L) m
  rw [producto t p,mul_comm (3^total K),producto t q] at l
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right l (positivo _))
    (fun e=>u.ne (igualdad p q e))

theorem sin_plazo (p : lee L x z) (q : lee K y z) :
    x<y ↔ 2^(14*largo L)*3^total K<2^(14*largo K)*3^total L := by
  change x<y ↔ factor K L<factor L K
  refine ⟨orden p q,fun h=>?_⟩
  rcases lt_trichotomy x y with a|rfl|a
  · exact a
  · exact (h.ne (igual_factor q p)).elim
  exact (h.not_ge (orden q p a).le).elim

end CodexBOrdenPorPendientes
#print axioms CodexBOrdenPorPendientes.crecimiento
#print axioms CodexBOrdenPorPendientes.igualdad
#print axioms CodexBOrdenPorPendientes.sin_plazo
