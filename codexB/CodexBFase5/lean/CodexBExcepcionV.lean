import CodexBVPrescrita

/- Codex B · Si el antecesor impar es múltiplo de tres, el camino
   que llega por ese brazo consta de divisiones seguidas.
   La V del 4 es la única que obliga a volver antes al vértice. -/
namespace CodexBExcepcionV
open IgualdadIdentitaria CodexBVertice CodexBPrimeraV
open CodexBAlturaClasica CodexBRelojMixto CodexBResiduoTrazo CodexBVPrescrita
variable {v x y a i m n J K H r s : ℕ}

theorem forzoso (p : a%3=0) (h : camino n x=a) : x=2^n*a := by
  induction n generalizing a with
  | zero => simpa [camino] using h
  | succ n ih =>
    rw [camino_mas_uno] at h
    have g : camino n x=2*a := by unfold paso at h;split at h <;> omega
    rw [pow_succ,mul_assoc]
    exact ih (by omega) g

theorem raiz (p : Brazo 4 (impar 4) y n) : n<2 := by
  by_contra! t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  have h := p.1
  rw [add_comm 2,camino_mas_uno,camino_mas_uno] at h
  change paso (paso (camino k y))=1 at h
  exact p.2.2 k (by omega) (by unfold paso at h;split_ifs at h <;> omega)

theorem unico (h : EsV v) (f : impar v%3=0) (n : ℕ) :
    Brazo v (impar v) (2^n*impar v) n := by
  have e := (brazos h).2.1
  refine ⟨by rw [pares le_rfl,Nat.sub_self,pow_zero,one_mul],
    by rw [paso_impar (brazos h).1,←e],?_⟩
  intro i l g
  rw [pares l] at g
  have a : (2^(n-i)*impar v)%3=0 := by rw [Nat.mul_mod,f,mul_zero];rfl
  omega

theorem necesario (h : EsV v) (t : 2≤n) (p : Par v x y m n) :
    4<v ∧ (impar v%3≠0 ∨ y=2^n*impar v) := by
  constructor
  · by_cases e : v=4
    · subst v;exact absurd (raiz p.2.1) t.not_gt
    unfold EsV at h
    omega
  by_cases g : impar v%3=0
  · exact .inr (forzoso g p.2.1.1)
  exact .inl g

theorem completa (h : EsV v) (t : 2≤n)
    (p : Ofrece v J K m n) (e : 1<modulo J K) : Abierta v := by
  obtain ⟨x,y,_,a,q⟩ := p 0 (by omega) 0 (by omega)
  obtain ⟨_,z,_,b,u⟩ := p 0 (by omega) 1 e
  obtain ⟨j,k⟩ := necesario h t q
  refine ⟨j,?_⟩
  by_contra f
  have e0 := a.2
  have e1 := b.2
  rw [k.resolve_left (not_not.mpr f)] at e0
  rw [(necesario h t u).2.resolve_left (not_not.mpr f)] at e1
  exact Nat.zero_ne_one (e0.symm.trans e1)

theorem lugares (h : EsV v) : Abierta v ↔
    4<v ∧ (v%18=4 ∨ v%18=16) := by
  unfold Abierta impar
  unfold EsV at h
  omega

theorem copia (h : EsV v) : ∃ u, (u=v ∨ u=4*v) ∧ EsV u ∧ Abierta u ∧ Identicos u v := by
  by_cases g : Abierta v
  · exact ⟨v,.inl rfl,h,g,identicos_refl _⟩
  unfold Abierta impar at g
  unfold EsV at h
  refine ⟨4*v,.inr rfl,by unfold EsV;omega,by unfold Abierta impar;omega,2,0,?_⟩
  change paso (paso (4*v))=v
  rw [paso_par (n:=4*v) (by omega),paso_par (by omega)]
  omega

end CodexBExcepcionV

#print axioms CodexBExcepcionV.forzoso
#print axioms CodexBExcepcionV.raiz
#print axioms CodexBExcepcionV.completa
#print axioms CodexBExcepcionV.lugares
#print axioms CodexBExcepcionV.copia

