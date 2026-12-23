import CodexBPalabraDelDibujo
import CodexBPegaEnUnaUve

/- Codex B · R173. Dos recorridos completos prefijados y una
   palabra binaria arbitraria entre ellos. El coste de la unión
   es independiente de la longitud de los tres objetos. -/
namespace CodexBPuenteConExtremos
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBRedFuncional (mantiene)
open CodexBResiduoDeLaUve (uve)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo inicio relojes union)
open CodexBCongruenciaDeTramos (espejo junta recorta)
open CodexBPegaEnUnaUve (pega)
open CodexBPalabraDelDibujo (Dentro lleva inserta largo desplaza)
open CodexBDosSignosParaElCentro (hueco Signo elige)
open CodexBVueltaDeUves (suma)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y v d i j r b : ℕ} {f : ℕ → ℕ}
set_option maxHeartbeats 1500000

theorem tres (p : viajero w) (q : viajero v) (g : viajero y)
    (e : uve (sigue^[i] w)=uve y) (u : uve (sigue^[d] y)=uve v) (j : ℕ) :
    ∃ x, viajero x ∧ Trazo w x i ∧ Trazo (sigue^[i] x) y d ∧
      Trazo (sigue^[i+d] x) v j := by
  obtain ⟨t,h,a,l⟩ := pega g q u j
  obtain ⟨x,k,c,m⟩ := pega p h (e.trans (inicio a)) (d+j)
  refine ⟨x,k,c,junta (recorta m (by omega)) (espejo a),?_⟩
  rw [add_comm i d,Function.iterate_add_apply]
  exact junta (desplaza m) l

theorem incorpora (p : viajero w) (q : viajero v) (m n k : ℕ) (h : ∀ i<k, f i≤1) :
    ∃ x d, viajero x ∧ 0<d ∧ Trazo w x m ∧ Trazo (sigue^[m+d] x) v n ∧
      reloj x (m+d+n)=reloj w m+16+k+(189+reloj v n) ∧
      Dentro x (m+d+n) (reloj w m+16) k f := by
  obtain ⟨y,d,g,e,u,t,l⟩ := CodexBCualquierCentro.libre (mantiene p m).1 q k f h
  obtain ⟨x,b,a,c,r⟩ := tres p q g e.symm u n
  have ps := (mantiene b m).1
  have ms := (relojes p b a).1
  have ds := (relojes ps g c).1
  have ns := (relojes (mantiene b (m+d)).1 q r).1
  have pos : 0<d := by have := (CodexBRelojDeMarcas.cotas g d).2;omega
  refine ⟨x,d,b,pos,a,r,?_,?_⟩
  · rw [suma,suma,ms,ds,ns,t]
    omega
  rw [ms]
  exact largo (inserta b (lleva g ps (espejo c) ⟨by omega,l⟩)) n

def Todos (x d r b : ℕ) := ∀ a, viajero a → Trazo x a d →
  Signo (punta a) (punta (sigue^[d] a)) r b

theorem test (p : viajero x) (a : b≤1)
    (t : reloj x d = i+hueco i j r+j)
    (h : Dentro x d i (hueco i j r) (fun _=>b)) : Todos x d r b := by
  intro y q l
  have s := elige (CodexBBajarUnaUve.positiva q) a (lleva p q l h).2
  rw [←t,(relojes p q l).1,union q d] at s
  exact s

def plazo (i j r : ℕ) := i+16+hueco (i+16) (189+j) r+(189+j)

theorem signos (p : viajero w) (q : viajero v) (m n r : ℕ) (a : b≤1) :
    ∃ x d, viajero x ∧ 0<d ∧ Trazo w x m ∧ Trazo (sigue^[m+d] x) v n ∧
      reloj x (m+d+n)=plazo (reloj w m) (reloj v n) r ∧ Todos x (m+d+n) r b := by
  obtain ⟨x,d,g,h,u,l,t,f⟩ := incorpora (f:=fun _=>b) p q m n
    (hueco (reloj w m+16) (189+reloj v n) r) (fun _ _=>a)
  exact ⟨x,d,g,h,u,l,t,test g a t f⟩

end CodexBPuenteConExtremos
#print axioms CodexBPuenteConExtremos.tres
#print axioms CodexBPuenteConExtremos.incorpora
#print axioms CodexBPuenteConExtremos.test
#print axioms CodexBPuenteConExtremos.signos
