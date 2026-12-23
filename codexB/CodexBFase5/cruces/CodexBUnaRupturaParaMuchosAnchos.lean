import CodexBDosVentanasQueSeDesplazan

/- Codex B · R275. La fecha de aparición del dibujo
   adicional se conserva para todos los anchos entre el
   ancho ensayado y esa fecha inclusive. -/
namespace CodexBUnaRupturaParaMuchosAnchos
open CodexBPrimerasPosicionesDeUnTexto (Igual cuenta recorta)
open CodexBCuentaExactaDeVentanas (completa exacta)
open CodexBDosVentanasQueSeDesplazan (prohibe)
variable {s : ℕ → ℕ} {i j k n m t : ℕ}
set_option maxHeartbeats 1500000

def Limpio (s : ℕ → ℕ) (k : ℕ) := ∀ i j, i<j → j≤k → ¬Igual s i j k
def Rompe (s : ℕ → ℕ) (t n : ℕ) :=
  (∀ u, cuenta s t u≤t ↔ u<n)

theorem limpio : Limpio s t ↔ t<cuenta s t t := by
  rw [←not_le,exacta le_rfl le_rfl,Nat.add_sub_cancel]
  unfold Limpio
  push Not
  rfl

theorem directo (h : Limpio s t) : Rompe s t t := by
  intro u
  rw [completa le_rfl,Nat.add_sub_cancel]
  refine ⟨?_,Or.inl⟩
  rintro (a|⟨i,j,l,r,g⟩)
  · exact a
  exact lt_of_not_ge (fun e=>h i j l r (recorta g e))

theorem paso (h : Rompe s t (n+1)) (l : t≤n) (a : t≤k) (b : k≤n+1) :
    Rompe s k (n+1) := by
  have g := (completa (s:=s) (K:=t) le_rfl (N:=n)).mp ((h n).mpr (by omega))
  rw [Nat.add_sub_cancel] at g
  obtain ⟨i,j,u,v,p⟩ := g.resolve_left (by omega)
  have f : ∀ r y, r<y → y≤t → ¬Igual s r y (n+1) := by
    intro r y c e z
    have t' := (h (n+1)).mp ((completa le_rfl).mpr (.inr
      ⟨r,y,c,e,by rw [Nat.add_sub_cancel];exact z⟩))
    omega
  have e : s (i+n)≠s (j+n) := by
    intro z
    apply f i j u v
    intro r y
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ y) with b|rfl
    · exact p r b
    exact z
  intro m
  rw [completa le_rfl,Nat.add_sub_cancel]
  constructor
  · rintro (w|⟨r,y,c,z,d⟩)
    · omega
    by_contra! q
    have t' := recorta d q
    rcases le_or_gt y t with l'|l'
    · exact f r y c l' t'
    exact prohibe u (by omega) p e c (by omega) (by omega) t'
  intro g
  exact Or.inr ⟨i,j,u,by omega,recorta p (by omega)⟩

theorem tramo (h : Rompe s t n) (a : t≤k) (b : k≤n) : Rompe s k n := by
  rcases eq_or_lt_of_le (a.trans b) with rfl|l
  · rwa [show k=t by omega]
  cases n with
  | zero => omega
  | succ n => exact paso h (by omega) a b

theorem cierra (h : Rompe s t n) (a : t≤n) : Limpio s n :=
  limpio.mpr (lt_of_not_ge (fun g=>Nat.lt_irrefl n ((tramo h a le_rfl n).mp g)))

theorem primero (h : Rompe s t n) (a : t≤n) :
    IsLeast {k | t≤k ∧ Limpio s k} n := by
  refine ⟨⟨a,cierra h a⟩,?_⟩
  intro k e
  by_contra! l
  exact (limpio.mp e.2).not_ge ((tramo h e.1 l.le k).mpr l)

end CodexBUnaRupturaParaMuchosAnchos
#print axioms CodexBUnaRupturaParaMuchosAnchos.limpio
#print axioms CodexBUnaRupturaParaMuchosAnchos.directo
#print axioms CodexBUnaRupturaParaMuchosAnchos.paso
#print axioms CodexBUnaRupturaParaMuchosAnchos.tramo
#print axioms CodexBUnaRupturaParaMuchosAnchos.cierra
#print axioms CodexBUnaRupturaParaMuchosAnchos.primero

