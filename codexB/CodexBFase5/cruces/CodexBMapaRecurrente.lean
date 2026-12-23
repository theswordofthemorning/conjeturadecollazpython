import CodexBEnsayoDeCierre

/- Codex B · Hipótesis previa de Omar. Las excepciones iniciales
   son libres. Dentro de un solo recorrido dos grupos iguales de
   b+1 uniones dejan de tener dos continuaciones distintas. -/
namespace CodexBMapaRecurrente
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M uve)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (Trazo inicio extiende)
open CodexBCongruenciaDeTramos (puntas recorta espejo junta)
open CodexBRedFuncional (mantiene)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y b d i j m n N : ℕ}
set_option maxHeartbeats 1300000

def techo (b : ℕ) := M*2^(45*b)
noncomputable def casilla (w b : ℕ) : Fin (techo b) :=
  ⟨punta w%techo b,Nat.mod_lt _ (by unfold techo M;positivity)⟩

def Cola (w n : ℕ) := ∃ i d, 0<d ∧ d≤n ∧ sigue^[d] (sigue^[i] w)=sigue^[i] w
def Paso (w b N : ℕ) :=
  ∀ i j, N ≤ i → i<j → j ≤ i+techo b →
    Trazo (sigue^[i] w) (sigue^[j] w) b → Trazo (sigue^[i] w) (sigue^[j] w) (b+1)
def Unica (w b : ℕ) := ∃ N, Paso w b N
def Distintas (x y b : ℕ) := Trazo x y b ∧ ¬Trazo x y (b+1)
def Bifurca (w b : ℕ) := ∃ x y d, 0<d ∧ d≤techo b ∧ Distintas x y b ∧
  ∀ N, ∃ i, N < i ∧ Trazo x (sigue^[i] w) (b+1) ∧ Trazo y (sigue^[i+d] w) (b+1)

theorem casilla_vale (p : viajero x) (q : viajero y) (h : casilla x b=casilla y b) : Trazo x y b :=
  (puntas p q).mpr (Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left _
    (Nat.pow_dvd_pow 2 (cotas p b).2)) (show punta x ≡ punta y [MOD techo b] from congrArg Fin.val h))

theorem palomar (p : viajero w) (N b : ℕ) :
    ∃ i j, N ≤ i ∧ i<j ∧ j ≤ i+techo b ∧ Trazo (sigue^[i] w) (sigue^[j] w) b := by
  let f (i : Fin (techo b+1)) := casilla (sigue^[N+i.val] w) b
  obtain ⟨i,j,t,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have e := casilla_vale (mantiene p (N+i.val)).1 (mantiene p (N+j.val)).1 h
  have u : i.val≠j.val := fun v=>t (Fin.ext v)
  rcases lt_or_gt_of_ne u with g|g
  · exact ⟨_,_,by omega,by omega,by omega,e⟩
  exact ⟨_,_,by omega,by omega,by omega,espejo e⟩

theorem prolonga (s : Paso w b N) (a : N ≤ i) (l : i<j) (k : j ≤ i+techo b)
    (h : Trazo (sigue^[i] w) (sigue^[j] w) b) (n : ℕ) :
    Trazo (sigue^[n+i] w) (sigue^[n+j] w) b := by
  induction n with
  | zero => simpa only [zero_add] using h
  | succ n ih =>
    have g := (extiende.mp (s _ _ (by omega) (by omega) (by omega) ih)).2
    rwa [Nat.succ_add,Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem induccion (p : viajero w) (h : Unica w b) : Cola w (techo b) := by
  obtain ⟨n,s⟩ := h
  obtain ⟨i,j,a,l,k,f⟩ := palomar p n b
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  refine ⟨i,d,by omega,by omega,(CodexBLimiteDelBucle.periodo (mantiene p i).1 (by omega : 0<d)).mp ?_⟩
  intro u
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_assoc,add_comm d i]
  exact inicio (prolonga s a l k f u)

theorem repite (a : sigue^[d] (sigue^[m] w)=sigue^[m] w) (h : m ≤ i) :
    sigue^[d] (sigue^[i] w)=sigue^[i] w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm m,Function.iterate_add_apply,←Function.iterate_add_apply,add_comm d,
      Function.iterate_add_apply,a]

theorem reconoce (e : sigue^[d] x=x) (f : sigue^[d] y=y) (l : 0<d)
    (r : d≤b+1) (h : Trazo x y b) (i : ℕ) : uve (sigue^[i] x)=uve (sigue^[i] y) := by
  have t : Function.IsPeriodicPt sigue d x := e
  have u : Function.IsPeriodicPt sigue d y := f
  rw [←t.iterate_mod_apply i,←u.iterate_mod_apply i]
  exact h _ (by have := Nat.mod_lt i l;omega)

theorem necesaria (c : Cola w (b+1)) : Unica w b := by
  obtain ⟨m,d,l,r,e⟩ := c
  exact ⟨m,fun i j a t _ h u _=>reconoce (repite e a) (repite e (a.trans t.le)) l r h u⟩

end CodexBMapaRecurrente
#print axioms CodexBMapaRecurrente.palomar
#print axioms CodexBMapaRecurrente.prolonga
#print axioms CodexBMapaRecurrente.induccion
#print axioms CodexBMapaRecurrente.reconoce
#print axioms CodexBMapaRecurrente.necesaria
