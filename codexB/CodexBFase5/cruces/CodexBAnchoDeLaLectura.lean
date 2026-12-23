import CodexBLongitudDeUnaCopia
import CodexBDosLetrasQueVuelven

/- Codex B · R226. Al recorrer una sola órbita de sitios, la
   complejidad de sus ventanas y el crecimiento de las alturas
   se limitan mutuamente. Un choque bajo el umbral es un retorno. -/
namespace CodexBAnchoDeLaLectura
open Salidas (iterar)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo mantiene tiempo cotas necesario avanza)
open CodexBCincoPorCuatro (codigo exacto)
open CodexBInduccionEnCincoLetras (peso Periodo)
open CodexBLongitudDeUnaCopia (cabe)
open IgualdadIdentitaria (Identicos)
open Finset (range)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x b i j m N : ℕ}
set_option maxHeartbeats 1650000

noncomputable def leidos (x N b : ℕ) :=
  ((range (N+1)).image (fun i=>codigo (U^[i] x) b)).card
def Tope (x N b : ℕ) := 3^N*(x+1)≤2^N*(9*2^b)

theorem por_altura (p : Sitio x) (h : Dibujo (U^[i] x) (U^[j] x) b)
    (a : U^[i] x<9*2^tiempo (U^[i] x) b)
    (c : U^[j] x<9*2^tiempo (U^[i] x) b) :
    U^[i] x=U^[j] x :=
  (necesario (mantiene p i) (mantiene p j) h).eq_of_lt_of_lt a c

theorem altura (p : Sitio x) (u : Tope x N b) (l : i≤N) : U^[i] x<9*2^b := by
  rw [←avanza]
  exact cabe u ((peso p i).trans l)

theorem rigida (p : Sitio x) (u : Tope x N b) (a : i≤N) (c : j≤N) :
    codigo (U^[i] x) b=codigo (U^[j] x) b ↔ U^[i] x=U^[j] x := by
  refine ⟨fun f=>?_,fun e=>congrArg (fun z=>codigo z b) e⟩
  have k := Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide : 0<2) (cotas (U^[i] x) b).1)
  exact por_altura p ((exacto (mantiene p i) (mantiene p j)).mp f)
    ((altura p u a).trans_le k) ((altura p u c).trans_le k)

theorem distintos (p : Sitio x) (u : Tope x N b) :
    leidos x N b=N+1 ↔ Set.InjOn (fun i=>U^[i] x) ↑(range (N+1)) := by
  unfold leidos
  have t : ((range (N+1)).image (fun i=>codigo (U^[i] x) b)).card=N+1 ↔
      Set.InjOn (fun i=>codigo (U^[i] x) b) ↑(range (N+1)) := by
    simpa only [Finset.card_range] using
      (Finset.card_image_iff (s:=range (N+1)) (f:=fun i=>codigo (U^[i] x) b))
  rw [t]
  constructor
  · intro h i a j c e
    exact h a c (congrArg (fun z=>codigo z b) e)
  intro h i a j c e
  exact h a c ((rigida p u (Nat.le_of_lt_succ (Finset.mem_range.mp a)) (Nat.le_of_lt_succ (Finset.mem_range.mp c))).mp e)

theorem cierra (p : Sitio x) (u : Tope x N b) (h : leidos x N b≤N) :
    ∃ i d, 0<d ∧ i+d≤N ∧ U^[d] (U^[i] x)=U^[i] x := by
  have z := mt (distintos p u).mpr (by omega)
  unfold Set.InjOn at z
  push Not at z
  obtain ⟨i,a,j,c,e,f⟩ := z
  have l := Finset.mem_range.mp a
  have k := Finset.mem_range.mp c
  rcases lt_or_gt_of_ne f with g|g
  · refine ⟨i,j-i,by omega,by omega,?_⟩
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel g.le];exact e.symm
  refine ⟨j,i-j,by omega,by omega,?_⟩
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel g.le];exact e

theorem uno (p : Sitio x) (u : Tope x N b) (h : leidos x N b≤N) (l : N≤1822) :
    Identicos x 1 := by
  obtain ⟨i,d,r,a,e⟩ := cierra p u h
  exact CodexBCincoPosiciones.corto p ⟨i,d,r,by omega,e⟩

theorem disponible (x N : ℕ) : ∃ b, Tope x N b := by
  let b := 3^N*(x+1)
  refine ⟨b,?_⟩
  exact (Nat.lt_pow_self (n:=b) (by decide : 1<2)).le.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0<9)).trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem criterio (p : Sitio x) :
    Function.Injective (fun i=>U^[i] x) ↔ ∀ N b, Tope x N b → leidos x N b=N+1 := by
  constructor
  · exact fun g _ _ u=>(distintos p u).mpr g.injOn
  intro g i j e
  obtain ⟨b,u⟩ := disponible x (i+j)
  exact ((distintos p u).mp (g _ _ u)) (Finset.mem_range.mpr (by omega : i < i+j+1))
    (Finset.mem_range.mpr (by omega : j < i+j+1)) e

end CodexBAnchoDeLaLectura
#print axioms CodexBAnchoDeLaLectura.por_altura
#print axioms CodexBAnchoDeLaLectura.rigida
#print axioms CodexBAnchoDeLaLectura.distintos
#print axioms CodexBAnchoDeLaLectura.cierra
#print axioms CodexBAnchoDeLaLectura.uno
#print axioms CodexBAnchoDeLaLectura.criterio

