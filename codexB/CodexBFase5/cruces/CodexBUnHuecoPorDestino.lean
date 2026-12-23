import CodexBRelojDeSetentaYTres

/- Codex B · Con tres impares libres y factor 73, la única
   congruencia que falla nunca es realizable. Todas las otras
   se realizan desde un plazo común. -/
namespace CodexBUnHuecoPorDestino
open CodexBRelojDeSetentaYTres (hueco tot)
open CodexBDestinosDeUnResiduo (tiempo obliga hay)
open CodexBSemillaDeProgresion (B C)
open CodexBImagenExacta (imagen)
open Salidas (iterar)
open Reinicios (peso)
attribute [local irreducible] Salidas.T iterar peso
variable {d h a K j z L : ℕ}
set_option maxHeartbeats 1600000

def omitido (A L j z : ℕ) := 27*A+2^(L+j)*72 ≡ 2^L*z [MOD 73]

theorem normal (g : 2^j ≡ z [MOD 27]) (A L : ℕ) :
    3^3*A+2^(L+j) ≡ 2^L*z [MOD 3^(2+1)] := by
  rw [pow_add 2 L j,add_comm (3^3*A)]
  exact (show 2^L*2^j+27*A ≡ 2^L*2^j [MOD 27] from
      Nat.add_mul_mod_self_left _ _ _).trans (g.mul_left _)

theorem nunca (v : peso d a+3=K) (g : 2^j ≡ z [MOD 27])
    (p : omitido (iterar d a) L j z) : z∉imagen a (B d h 73) (d+L) K := by
  intro f
  have t := (obliga f).2
  unfold hay C at t
  rw [show K-peso d a=3 by omega] at t
  apply (hueco _ _ _).mp _ p
  exact CodexBLecturaDeEstados.necesaria (by decide) (by decide)
    (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega : 2+1≤K+h)) _)
    (dvd_mul_left _ _) (normal g _ _) t

theorem exacto (p : a<B d h 73) (v : peso d a+3=K)
    (g : 2^j ≡ z [MOD 27]) (u : z%3≠0) (e : tiempo K h 73 L) :
    z∈imagen a (B d h 73) (d+L) K ↔ ¬omitido (iterar d a) L j z := by
  have n : 3^(K-peso d a)*iterar d a+2^(L+j) ≡ 2^L*z [MOD 3^(2+1)] := by
    rw [show K-peso d a=3 by omega]
    exact normal g _ _
  rw [CodexBLecturaDeEstados.consulta (by decide) (by decide) (by decide)
    (by decide) tot (by omega) p (by omega) u e n,show K-peso d a=3 by omega,hueco]
  rfl

theorem permanente (v : peso d a+3=K) (g : 2^j ≡ z [MOD 27])
    (u : 2^j*72 ≡ z [MOD 73]) (m : iterar d a ≡ 0 [MOD 73]) (L h : ℕ) :
    z∉imagen a (B d h 73) (d+L) K := by
  apply nunca v g
  unfold omitido
  rw [pow_add,mul_assoc (2^L)]
  exact ((m.mul_left 27).add (u.mul_left (2^L))).trans (by simp [Nat.ModEq])

end CodexBUnHuecoPorDestino
#print axioms CodexBUnHuecoPorDestino.normal
#print axioms CodexBUnHuecoPorDestino.nunca
#print axioms CodexBUnHuecoPorDestino.exacto
#print axioms CodexBUnHuecoPorDestino.permanente
