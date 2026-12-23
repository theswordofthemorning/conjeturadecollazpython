import CodexBMismasEntradas

/- Codex B · En la primera ecuación del cruce, sin entrada al
   origen corto, su clase es uno o siete módulo nueve. Sólo
   quedan seis etiquetas que puedan competir así. -/
namespace CodexBSeisSalidas
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBNudoCorto
open CodexBNudoDeV (En origen)
open CodexBCincoPuertas CodexBTextoDeUves CodexBPrevioDeV
open CodexBDosExcepciones CodexBCuentaCatorce
open QuinceMenos
variable {r s t m x y z a : ℕ}

def especial (m : ℕ) := m∈([308863,310015,428671,112255,113407,232063] : List ℕ)
instance (m : ℕ) : Decidable (especial m) := by unfold especial;infer_instance

set_option maxRecDepth 60000
set_option maxHeartbeats 245000000
set_option Elab.async false

theorem filtro : pendientes.all (fun r=>decide
    (4*iterar 16 r%81∈([5,32,59] : List ℕ) → iterar 14 r%4=2))=true := by decide +kernel

theorem tabla : fuente.all (fun m=>decide
    (especial m ↔ (m%9=1 ∨ m%9=7) ∧ iterar 2 m%4096=puerta (salida m)))=true := by
  decide +kernel

attribute [local irreducible] T iterar peso pendientes fuente
set_option maxRecDepth 4000
set_option maxHeartbeats 700000

theorem dos (p : Cita m s 14 x z) :
    especial m ↔ (x%9=1 ∨ x%9=7) ∧ iterar 2 x%4096=puerta s := by
  have v := CodexBIntermedioNecesario.necesario p
  have f := of_decide_eq_true (List.all_eq_true.mp tabla _ (CodexBRestosDeEntrada.sube p.1.1 v))
  have j := (rasgo (CodexBPadresAltos.todas p.2.1.1)).2.1
  have i : s%9≠6 := by intro h;apply (datos p.1.1).1;rwa [h] at v
  have e := salida_de (by unfold CodexBDoceIntermedios.fila;omega : CodexBDoceIntermedios.fila (s%9)) v
  have u : x=m+2^2*(4096*(36*(x/589824))) := by
    have h := origen p.1;rw [P] at h;omega
  have a : iterar 2 x%4096=iterar 2 m%4096 := by
    rw [u,(alzar _ _ _).1,mul_left_comm (3^_) 4096,Nat.add_mul_mod_self_left]
  rw [f,e,show puerta (s%9)=puerta s by simp [puerta],a,show x%9=m%9 by have := p.1.2;omega]

theorem anterior (p : En r a) (q : En m x) (f : 4*iterar 16 a=3*V x+2)
    (h : ¬previo x) : x%9=1 ∨ x%9=7 := by
  by_contra! g
  have e := CodexBRestosDeEntrada.prefijo p
  have j : 4*iterar 16 r%81∈([5,32,59] : List ℕ) := by
    rw [V] at f
    rw [show 4*iterar 16 r%81=9*(x%9)+5 by omega]
    rcases CodexBOrdenDeEntradas.restos q with u|u|u|u|u <;> first | omega | rw [u];decide
  have l := of_decide_eq_true (List.all_eq_true.mp filtro _ p.1) j
  have b : a=r+2^14*(4*(9*(a/589824))) := by
    have := origen p;rw [P] at this;omega
  have i := CodexBDosLecturas.con_par
    (x:=a) (by rw [b,(alzar _ _ _).1,mul_left_comm (3^_) 4,Nat.add_mul_mod_self_left,l]) f
  exact h ⟨.una r m,a,show Cita r m 14 a x from ⟨p,q,i⟩⟩

theorem necesario (p : Nudo r s a z) (q : Cita m s 14 x z) (h : ¬previo x)
    (b : ¬CodexBCortesPorPadre.corto m) :
    especial m ∧ iterar 2 x%4096=puerta s := by
  rcases CodexBPuertasCompatibles.puertas p q with l|⟨l,u⟩
  · exact ⟨(dos q).mpr ⟨anterior p.1 q.1 (CodexBDosLecturas.ordinaria p q l) h,l⟩,l⟩
  have i := CodexBDosLecturas.otra p q l u
  rw [V] at i
  exfalso
  apply b
  have j := q.1.2
  refine ⟨by omega,fun e=>?_⟩
  have f : 4*iterar 16 a%243=212 := by omega
  exact (CodexBOrdenDeEntradas.ficha p.1).1 (by rw [f];decide) |>.2 f

end CodexBSeisSalidas
#print axioms CodexBSeisSalidas.filtro
#print axioms CodexBSeisSalidas.tabla
#print axioms CodexBSeisSalidas.dos
#print axioms CodexBSeisSalidas.necesario
