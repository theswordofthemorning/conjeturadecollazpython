import CodexBOchoPasos

/- Codex B · Las nueve copias por potencias de cuatro recorren los
   nueve índices módulo 9. Uno solo da el primer encuentro de ocho pasos. -/
namespace CodexBNueveCopias
open IgualdadIdentitaria CodexBPrimeraV CodexBVertice CodexBOchoPasos
variable {v x e q b a : ℕ}

theorem nueve (g : EsV v) :
    ∃ e : Fin 9, ∀ j : Fin 9, (4^j.val*v)%54=22 ↔ j=e := by
  have tabla : ∀ r : Fin 54, r.val%6=4 →
      ∃ e : Fin 9, ∀ j : Fin 9, (4^j.val*r.val)%54=22 ↔ j=e := by decide +kernel
  have l : (v%54)%6=4 := by unfold EsV at g;omega
  obtain ⟨i,h⟩ := tabla ⟨v%54,Nat.mod_lt _ (by decide)⟩ l
  refine ⟨i,fun j=>?_⟩
  have z := h j
  change (4^j.val*(v%54))%54=22 ↔ j=i at z
  rwa [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod] at z

theorem elige (g : EsV v) : ∃ e<9, ∃ q, 4^e*v=centro q := by
  obtain ⟨j,h⟩ := nueve g
  have u := (h j).mpr rfl
  refine ⟨j,j.isLt,(4^j.val*v)/54,?_⟩
  unfold centro
  omega

theorem cuadruplica (g : EsV v) (e : ℕ) : EsV (4^e*v) := by
  unfold EsV at *
  induction e with
  | zero => simpa using g
  | succ e h => rw [pow_succ',mul_assoc];omega

theorem vuelve (e v : ℕ) : camino (2*e) (4^e*v)=v := by
  rw [show 4^e=2^(2*e) by rw [pow_mul];rfl,CodexBAlturaClasica.pares le_rfl,
    Nat.sub_self,pow_zero,one_mul]

theorem copia (g : EsV v) (b : ℕ) :
    ∃ e, b≤e ∧ e<b+9 ∧ ∃ q, centro q=4^e*v ∧
      camino 8 (A q)=4^e*v ∧ camino 8 (B q)=4^e*v ∧ Unico (A q) (B q) 8 8 ∧
      camino (8+2*e) (A q)=v ∧ camino (8+2*e) (B q)=v := by
  obtain ⟨j,l,q,w⟩ := elige (cuadruplica g b)
  rw [←mul_assoc,←pow_add] at w
  obtain ⟨u,t,s⟩ := ocho q
  refine ⟨j+b,by omega,by omega,q,w.symm,u.trans w.symm,t.trans w.symm,s,?_,?_⟩
  · rw [camino_suma,u,←w,vuelve]
  · rw [camino_suma,t,←w,vuelve]

theorem toca (p : 0<x) : ∃ v, EsV v ∧ Identicos x v := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2=0
    · obtain ⟨v,g,t⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨v,g,identicos_trans ⟨1,0,paso_par h⟩ t⟩
    exact ⟨3*x+1,by unfold EsV;omega,1,0,paso_impar (n:=x) (by omega)⟩

theorem cada (p : 0<x) (b : ℕ) : ∃ q≥b, Identicos x (A q) := by
  obtain ⟨v,g,s⟩ := toca p
  obtain ⟨e,l,_,q,t,_,_,_,u,_⟩ := copia g (54*b+22)
  have k : e<4^e :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n:=e)) (Nat.pow_le_pow_left (by decide) _)
  have h := k.trans_le (Nat.le_mul_of_pos_right _ (show 0<v by unfold EsV at g;omega))
  unfold centro at t
  exact ⟨q,by omega,identicos_trans s (identicos_symm ⟨8+2*e,0,u⟩)⟩

def Diagonal (b : ℕ) : Prop := ∀ q≥b, Identicos (B q) (A (q+1))

theorem sigue (r : Diagonal b) (g : b≤q) : Identicos (A b) (A q) := by
  induction q,g using Nat.le_induction with
  | base => exact identicos_refl _
  | succ k l ih => exact identicos_trans (identicos_trans ih (une k)) (r _ l)

theorem diagonal (b : ℕ) : Diagonal b ↔ Collatz := by
  constructor
  · intro r x p
    obtain ⟨u,l,h⟩ := cada p b
    obtain ⟨w,t,g⟩ := cada (by decide : 0<1) b
    exact (llega_a_1_iff _).mpr (identicos_trans h (identicos_trans (identicos_symm
      (sigue r l)) (identicos_trans (sigue r t) (identicos_symm g))))
  intro r i _
  have t := (llega_a_1_iff _).mp (r (B i) (by unfold B;omega))
  have h := (llega_a_1_iff _).mp (r (A (i+1)) (by unfold A;omega))
  exact identicos_trans t (identicos_symm h)

end CodexBNueveCopias
#print axioms CodexBNueveCopias.nueve
#print axioms CodexBNueveCopias.copia
#print axioms CodexBNueveCopias.cada
#print axioms CodexBNueveCopias.diagonal
