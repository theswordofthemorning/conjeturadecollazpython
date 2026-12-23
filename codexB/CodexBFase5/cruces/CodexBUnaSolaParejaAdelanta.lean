import CodexBUltimoAnchoSinRepetidos

/- Codex B · R278. Basta la PRIMERA repetición a un ancho fijo.
   Además permite retroceder hasta el índice j de la pareja. -/
namespace CodexBUnaSolaParejaAdelanta
open Salidas (iterar)
open CodexBPrimerasPosicionesDeUnTexto (Igual cuenta recorta)
open CodexBCuentaExactaDeVentanas (completa)
open CodexBDosVentanasQueSeDesplazan (prohibe)
open CodexBElRelojDeLasParidades (bits Distintos fecha valor paridad valoracion)
open CodexBPrimerAnchoSinRepetidos (Separa distintos reloj unica restos)
open CodexBUnaRupturaParaMuchosAnchos (Rompe cierra tramo)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x t k i j n : ℕ}
set_option maxHeartbeats 1600000

def Primera (x k i j : ℕ) :=
  i<j ∧ j≤k ∧ iterar i x ≡ iterar j x [MOD 2^k] ∧
  ∀ r y, r<y → y<j → ¬iterar r x ≡ iterar y x [MOD 2^k]

theorem existe (h : ¬Separa x k) : ∃ i j, Primera x k i j := by
  unfold Separa at h
  push Not at h
  have g : ∃ j, j≤k ∧ ∃ i<j, iterar i x ≡ iterar j x [MOD 2^k] := by
    obtain ⟨i,j,l,a,e⟩ := h
    exact ⟨j,a,i,l,e⟩
  obtain ⟨l,i,a,e⟩ := Nat.find_spec g
  exact ⟨i,_,a,l,e,fun r y b c d=>Nat.find_min g c ⟨c.le.trans l,r,b,d⟩⟩

theorem hasta (h : Primera x k i j) (v : iterar i x≠iterar j x) : Distintos x j := by
  intro r y a b e
  rcases lt_or_eq_of_le b with l|rfl
  · exact h.2.2.2 r y a l (by rw [e])
  have w := h.2.2.1
  rw [←e] at w
  rcases lt_trichotomy i r with p|p|p
  · exact h.2.2.2 _ _ p a w
  · exact v (p.symm ▸ e)
  exact h.2.2.2 _ _ p h.1 w.symm

theorem regla (h : Primera x k i j) (u : k≤n)
    (g : iterar i x ≡ iterar j x [MOD 2^n]) (e : ¬iterar i x ≡ iterar j x [MOD 2^(n+1)]) :
    Rompe (bits x) j (n+1) := by
  have a := paridad.mpr g
  have b : bits x (i+n) ≠ bits x (j+n) := by
    intro r
    apply e
    apply paridad.mp
    intro p f
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ f) with t|rfl
    · exact a _ t
    exact r
  intro m
  rw [completa le_rfl,Nat.add_sub_cancel]
  constructor
  · rintro (l|⟨r,y,v,w,d⟩)
    · exact lt_of_lt_of_le l ((h.2.1.trans u).trans (by omega))
    by_contra! f
    rcases lt_or_eq_of_le w with p|rfl
    · exact h.2.2.2 _ _ v p (paridad.mp (recorta d (by omega)))
    exact prohibe h.1 (h.2.1.trans u) a b v le_rfl (by have := h.2.1;omega)
      (recorta d f)
  intro r
  exact .inr ⟨i,j,h.1,le_rfl,recorta a (by omega)⟩

theorem par (h : Primera x k i j) (v : iterar i x≠iterar j x) :
    k≤valor x (i,j) ∧ Rompe (bits x) j (valor x (i,j)+1) := by
  have a := hasta h v
  have l := (valoracion a h.1 le_rfl).mp h.2.2.1
  exact ⟨l,regla h l ((valoracion a h.1 le_rfl).mpr le_rfl)
    (fun w=>Nat.not_succ_le_self _ ((valoracion a h.1 le_rfl).mp w))⟩

theorem anticipa (h : Primera x k i j) (v : iterar i x≠iterar j x) :
    Separa x (valor x (i,j)+1) := by
  obtain ⟨l,g⟩ := par h v
  exact restos.mpr (cierra g (by have := h.2.1;omega))

theorem formula (h : Primera x k i j) (v : iterar i x≠iterar j x)
    (a : j≤t) (b : t≤valor x (i,j)+1) :
    Distintos x t ∧ fecha x t t=valor x (i,j)+1 := by
  have p := distintos (anticipa h v) b
  exact ⟨p,unica (reloj p (by have := h.1;omega)) (tramo (par h v).2 a b)⟩

theorem ciclo (h : Primera x k i j) (e : iterar i x = iterar j x) :
    ∀ t, j≤t → ¬Separa x t :=
  fun t l g=>g i j h.1 l (by rw [e])

end CodexBUnaSolaParejaAdelanta
#print axioms CodexBUnaSolaParejaAdelanta.existe
#print axioms CodexBUnaSolaParejaAdelanta.hasta
#print axioms CodexBUnaSolaParejaAdelanta.regla
#print axioms CodexBUnaSolaParejaAdelanta.par
#print axioms CodexBUnaSolaParejaAdelanta.anticipa
#print axioms CodexBUnaSolaParejaAdelanta.formula
#print axioms CodexBUnaSolaParejaAdelanta.ciclo

