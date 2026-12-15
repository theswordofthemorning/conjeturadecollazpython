/- El umbral uniforme de la racha inicial en la obstrucción por
   bloques es uno. Con cero ya hay visitas directas al primer par. -/
import CuatroIniciales
import BloquesSinTope
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem bastaUno {n s E q : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (u : 1≤s) (x : iterar 16 n+1=2^s*q) (c : 2^(4*E) ∣ 11*(3^s*q)+27) :
    ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  have f := unos x
  rw [←Salidas.sumar] at f
  have v : 2^(4*E) ∣ 11*(iterar (16+s) n+1)+27 := by rwa [f]
  have t := pesoPendiente p
  have g : 16+s-peso (16+s) n≤5 := by
    rw [sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,x⟩)]
    omega
  have a := cortesIniciales p (by omega) u x v
  intro h i l
  by_cases q : h≤4*84
  · exact a h l q i
  exact mesetaBloque (ochentaCuatro g) v (a _ (by omega) (Nat.le_refl _) (by decide)) h (by omega) l

theorem unImparBloques {r s : Nat} (p : r%589824 ∈ QuinceMenos.pendientes)
    (u : 1≤s) (E : Nat) (e : 0<E) (K : Nat) :
    ∃ n q b, K<n ∧ n%589824=r%589824 ∧ iterar 16 n+1=2^s*q ∧ q%2=1 ∧
    11*(3^s*q)+27=2^(4*E)*b ∧ ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  obtain ⟨n,q,b,l,g,x,c⟩ := buscarBloques r s E K
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤4*E by omega))
    (show 2^(4*E) ∣ 11*(3^s*q)+27 from ⟨_,c⟩)
  have v : (3^s*q)%2=1 := by omega
  rw [Nat.mul_mod,imparTres] at v
  exact ⟨n,q,b,l,g,x,by omega,c,bastaUno (g.symm ▸ p) u x ⟨b,c⟩⟩

theorem fallaCero : ∃ n : Nat, n%589824 ∈ QuinceMenos.pendientes ∧
    (iterar 16 n+1)%2=1 ∧ 2^(4*3) ∣ 11*(iterar 16 n+1)+27 ∧ Directa n 17 := by
  refine ⟨1654572891,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply daDirecta
    refine ⟨1490797039,1,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel

#print axioms bastaUno
#print axioms unImparBloques
#print axioms fallaCero
end RamaImpar
