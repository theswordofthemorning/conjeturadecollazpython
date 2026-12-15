/- Una única longitud inicial, fijada antes del número de bloques,
   basta en cada una de las 6800 progresiones. -/
import MesetaBloque
import BarreraFinal
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem hastaBloque {n s E q b K : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (l : K≤E) (k : 0<K) (hs : 4*K+17≤s)
    (x : iterar 16 n+1=2^s*q) (c : 11*(3^s*q)+27=2^(4*E)*b) :
    ∀ h, 0<h → h≤4*K → Falla n (16+s+h) := by
  obtain ⟨u,v⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4*K≤4*E by omega))
    (show 2^(4*E) ∣ 11*(3^s*q)+27 from ⟨b,c⟩)
  exact fallaBloques p (List.all_eq_true.mp Altos.completas _ p) k hs x v

theorem todosBloques {n s E q b : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : 0<E) (hs : 353≤s)
    (x : iterar 16 n+1=2^s*q) (c : 11*(3^s*q)+27=2^(4*E)*b) :
    ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  by_cases l : E≤84
  · exact hastaBloque p (Nat.le_refl _) e (by omega) x c
  have a := hastaBloque (K:=84) p (by omega) (by decide) hs x c
  have f := unos x
  rw [←Salidas.sumar] at f
  have v : 2^(4*E) ∣ 11*(iterar (16+s) n+1)+27 := ⟨b,by rw [f,c]⟩
  have g : 16+s-peso (16+s) n≤5 := by
    rw [sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,x⟩)]
    have := pesoPendiente p
    omega
  intro h i u
  by_cases q : h≤4*84
  · exact a h i q
  exact mesetaBloque (ochentaCuatro g) v (a _ (by decide) (Nat.le_refl _)) h (by omega) u

theorem bloquesSinTope {r s : Nat} (p : r%589824 ∈ QuinceMenos.pendientes)
    (hs : 353≤s) (E : Nat) (e : 0<E) (K : Nat) :
    ∃ n q b, K<n ∧ n%589824=r%589824 ∧ iterar 16 n+1=2^s*q ∧
    11*(3^s*q)+27=2^(4*E)*b ∧ ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  obtain ⟨n,q,b,l,g,x,c⟩ := buscarBloques r s E K
  exact ⟨n,q,b,l,g,x,c,todosBloques (g.symm ▸ p) e hs x c⟩

#print axioms hastaBloque
#print axioms todosBloques
#print axioms bloquesSinTope
end RamaImpar
