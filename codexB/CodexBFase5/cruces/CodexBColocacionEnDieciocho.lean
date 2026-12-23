import CodexBRodeoDeLosCortes

/- Codex B · Para una posición de partida de hasta 18 tritos
   hay una preimagen de cualquier unidad. La ruta se mantiene
   en la ventana de 44 y emplea a lo sumo dos pasos impares. -/
namespace CodexBColocacionEnDieciocho
open CodexBPresupuestoDeRodeo (Via)
open CodexBPreimagenesConRelevo (llega)
open CodexBRedPorPrimerCorte (concatena comienza)
open CodexBRodeoDeLosCortes (libre vuelta prepara dobla)
open CodexBVentanaTernaria (largo recorta)
open CodexBPasoTernario (unidad ajusta)
variable {a u x y z h k n m Q : ℕ}

def cubre (h n m : ℕ) := ∀ a z, a%3≠0 → z%3≠0 →
    ∃ y, y ≡ a [MOD 3^h] ∧ Via y z n m

theorem coloca (p : a%3≠0) (q : u%3≠0) (k : ℕ) :
    ∃ i≤largo k, 2^i*u ≡ a [MOD 3^(k+1)] := by
  obtain ⟨i,v,_,e⟩ := ajusta p q 0 (k+1)
  exact ⟨_,(Nat.mod_lt i (by unfold largo;positivity)).le,
    ((recorta i k).mul_right u).trans (by rw [e];exact Nat.add_mul_mod_self_left _ _ _)⟩

theorem entrega (h : ∀ z, z%3≠0 → ∃ u, u%3≠0 ∧ z≤Q*u ∧ Via u z n m ∧ libre u (largo k)) :
    cubre (k+1) (largo k+n) m := by
  intro a z p q
  obtain ⟨u,f,_,g,b⟩ := h _ q
  obtain ⟨i,l,e⟩ := coloca p f k
  exact ⟨_,e,((dobla f b l).une g).amplia (Nat.add_le_add_right l _) (by omega)⟩

theorem catorce : cubre 14 6377292 1 :=
  entrega (k:=13) (Q:=2) (n:=3188646) (fun _ p=>prepara p (by decide))

theorem dieciocho : cubre 18 516560918 2 :=
  entrega (k:=17) (Q:=4) (n:=258280592) (fun _ p=>vuelta p)

theorem reduce (f : cubre k n m) (l : h≤k) : cubre h n m := by
  intro a z p q
  obtain ⟨x,e,g⟩ := f _ _ p q
  exact ⟨x,e.of_dvd (pow_dvd_pow 3 l),g⟩

theorem escala (p : z%3≠0) (K : ℕ) : ∃ y>K, y%3≠0 ∧ llega y z := by
  induction K with
  | zero => exact ⟨z,by omega,p,comienza _ _⟩
  | succ K ih =>
    obtain ⟨w,l,q,h⟩ := ih
    obtain ⟨u,t,a,g,b⟩ := prepara q (n:=2) (by decide)
    exact ⟨2^2*u,by omega,unidad _ t _,concatena ((dobla t b le_rfl).une g).llega44 h⟩

theorem altos (f : cubre h n m) (p : a%3≠0) (q : z%3≠0) (K : ℕ) :
    ∃ y>K, y ≡ a [MOD 3^h] ∧ llega y z := by
  obtain ⟨v,l,e,t⟩ := escala q (2^n*K)
  obtain ⟨w,u,g⟩ := f _ _ p e
  have via := g.llega44
  obtain ⟨j,b,_,c,_⟩ := g
  have r := (CodexBSinRadioDeEncuentro.acota j w).2
  rw [c] at r
  exact ⟨w,Nat.lt_of_mul_lt_mul_left ((l.trans_le r).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b))),u,concatena via t⟩

end CodexBColocacionEnDieciocho
#print axioms CodexBColocacionEnDieciocho.catorce
#print axioms CodexBColocacionEnDieciocho.dieciocho
#print axioms CodexBColocacionEnDieciocho.altos
