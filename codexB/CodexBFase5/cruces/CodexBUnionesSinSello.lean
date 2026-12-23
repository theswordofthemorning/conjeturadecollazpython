import CodexBTodasLasUniones

/- Codex B · R179–R180. El fallo se produce en las uniones
   reales de la red en alturas sin cota. Siempre se toma la
   misma altura de partida al probar todos los plazos. -/
namespace CodexBUnionesSinSello
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (punta)
open CodexBRelojDeMarcas (reloj)
open CodexBTodasLasUniones (Union Sitio sitio)
open CodexBUnaSolaCancelacion (Sello)
open CodexBPrimeroUnImpar (llega)
open CodexBNuncaEseSello (ninguno)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
set_option maxHeartbeats 1350000

def altura (j : ℕ) := 2^(10+18*j)/3

theorem forma (j : ℕ) : 2^(10+18*j)=3*altura j+1 ∧ altura j%9=8 ∧ 2<altura j := by
  have e : 2^(10+18*j)%27=25 := by
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^18),
      show 2^18%27=1 by decide,one_pow]
    decide
  have g := Nat.mod_le (2^(10+18*j)) 27
  unfold altura
  omega

theorem gran_altura (j : ℕ) : j<altura j := by
  have u : 3*j+1<2^(10+18*j) :=
    lt_trans (by omega) (Nat.lt_two_pow_self (n:=10+18*j))
  have := forma j
  omega

theorem cada (j : ℕ) :
    ∃! w, viajero w ∧ punta w=altura j ∧ iterar (10+18*j) (punta w)=1 ∧
      ∀ n, ¬Sello (punta w) n := by
  obtain ⟨e,u,r⟩ := forma j
  obtain ⟨w,⟨p,k⟩,a⟩ := CodexBTodasLasUniones.unica (sitio (Or.inr u))
  refine ⟨w,⟨p,k,?_,?_⟩,fun v t=>a v ⟨t.1,t.2.1⟩⟩
  · rw [k];exact (llega e r).1
  rw [k];exact ninguno e r

theorem falla (B : ℕ) :
    ∃ w, viajero w ∧ B<punta w ∧ (∃ i, iterar i (punta w)=1) ∧
      ∀ d, ¬Sello (punta w) (reloj w d) := by
  obtain ⟨w,⟨p,a,h,f⟩,_⟩ := cada B
  exact ⟨w,p,by rw [a];exact gran_altura B,⟨_,h⟩,fun _=>f _⟩

end CodexBUnionesSinSello
#print axioms CodexBUnionesSinSello.forma
#print axioms CodexBUnionesSinSello.gran_altura
#print axioms CodexBUnionesSinSello.cada
#print axioms CodexBUnionesSinSello.falla
