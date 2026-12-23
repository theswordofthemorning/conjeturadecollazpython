import CodexBCopiaDeUnGrupo
import CodexBFilasDescenso

/- Codex B · Se elige cualquier clase verdadera. En ella aparecen
   copias de todos los grupos finitos que se pidan simultáneamente,
   con todos sus terminales sincronizados a una fecha y peso comunes. -/
namespace CodexBGruposEnCadaClase
open CodexBAlturaDeUnGrupo CodexBPerfilDeUnGrupo CodexBComponenteIlimitada
open CodexBDilatacionDeUnGrupo (copia perfil)
open CodexBCopiaDeUnGrupo (separa)
open CodexBRedDeOmar (misma_clase)
open CodexBFilasDescenso (Cae cae fase)
open CodexBFilasEnteras (Filas)
open IgualdadIdentitaria (Identicos identicos_trans)
open Salidas (iterar)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x z h N L M t i d w b B : ℕ}

theorem coloca (p : 0<M) (v : 0<x) (f : Filas M (L+N) t d w (iterar d x))
    (u : 2*w+b<d) (l : i≤L) (a : z≤N) :
    Cae d w b (z+M*(t+i)) (iterar d x) := by
  have r : i+z/M≤L+N := Nat.add_le_add l ((Nat.div_le_self _ _).trans a)
  have e : z+M*(t+i)=z%M+M*(t+(i+z/M)) := by
    calc
      _ = z%M+M*(z/M)+M*(t+i) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [e]
  exact cae (BasesPadres.positivo _ _ v) (f _ r _ (Nat.mod_lt _ p)) u

def Comunes (x h k z d w b : ℕ) :=
  Cae d w b (copia h k z) (iterar d x) ∧ Mismo z (copia h k z) ∧
  ∀ y∈grupo (copia h k z), 2^b*x<y ∧ Identicos x y

theorem aplica (a : terminal z) (u : tope h z)
    (f : Cae d w b (copia h t z) (iterar d x)) (l : 2^b*x<t) :
    Comunes x h t z d w b := by
  refine ⟨f,perfil u t,fun y e=>⟨l.trans_le (separa u a t e),?_⟩⟩
  have m : Identicos x (copia h t z) :=
    (CodexBIdentidad.shortcut _ _).mpr ⟨d,d,f.1.1.symm⟩
  exact identicos_trans m (misma_clase e)

theorem simultaneo (p : 0<x) (h N L B b : ℕ) :
    ∃ W, ∀ w≥W, ∃ H, ∀ d≥H, ∃ t>B, ∀ i≤L, ∀ z≤N, terminal z →
      tope h z → Comunes x h (t+i) z d w b := by
  obtain ⟨W,g⟩ := fase p (positivo h) (L+N) (B+2^b*x) b
  refine ⟨W,fun w l=>?_⟩
  obtain ⟨H,f⟩ := g w l
  refine ⟨H,fun d j=>?_⟩
  obtain ⟨t,e,m,c⟩ := f d j
  refine ⟨t,by omega,fun i u z a q r=>?_⟩
  exact aplica q r (coloca (positivo h) p c m u a) (by omega)

theorem cualquiera (p : 0<x) (N L B b : ℕ) :
    ∃ d w t, B<t ∧ ∀ i≤L, ∀ z≤N, terminal z →
      Comunes x (techo N) (t+i) z d w b := by
  obtain ⟨W,g⟩ := simultaneo p (techo N) N L B b
  obtain ⟨H,f⟩ := g W le_rfl
  obtain ⟨t,e,m⟩ := f H le_rfl
  refine ⟨H,W,t,e,fun i l z a q=>m _ l z a q ?_⟩
  intro y n r
  have b0 := logaritmo _ _ _ r
  have := Nat.log_mono_right (b:=3) (Nat.add_le_add_right a 1)
  unfold techo at b0 ⊢
  omega

end CodexBGruposEnCadaClase
#print axioms CodexBGruposEnCadaClase.aplica
#print axioms CodexBGruposEnCadaClase.simultaneo
#print axioms CodexBGruposEnCadaClase.cualquiera
