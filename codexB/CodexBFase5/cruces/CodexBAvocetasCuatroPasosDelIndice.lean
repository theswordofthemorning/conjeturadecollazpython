import CodexBAvocetasElRastroDeUnFallo

/- Codex B · R963 · Avocetas. Cada cambio a distancia 9P en los tres primeros pisos de las unidades induce un índice tocado a altura 81P, con P potencia de tres. -/
namespace CodexBAvocetasCuatroPasosDelIndice
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasSeisRestosYUnaVuelta (indice lee codigo)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno impar_D)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z r n D P k w i j e a b M : ℕ} {f : Fila}
open CodexBAvocetasLasComparacionesRotas (rotas limpio rota todos par)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
theorem corre (x P : ℕ) :
    ∃ e≤5, indice (x+9*P)=indice x+2^e*P := by
  have a : (x+9*P)%9=x%9 := Nat.add_mul_mod_self_left _ _ _
  unfold indice
  rw [a]
  split_ifs
  · exact ⟨3,by omega,by omega⟩
  · exact ⟨2,by omega,by omega⟩
  · exact ⟨1,by omega,by omega⟩
  · exact ⟨4,by omega,by omega⟩
  · exact ⟨5,by omega,by omega⟩
  exact ⟨0,by omega,by omega⟩

theorem bajo (p : x%3≠0) (c : x<36*P) : indice x≤3*(81*P) := by
  obtain ⟨_,e,t,v⟩ := codigo p
  have a := Nat.mul_le_mul_right x
    (Nat.pow_le_pow_right (by decide : 0<2) t)
  omega

theorem toca (u : Respeta f) (a : x∈ajenos (3^(w+2)) f) :
    ∃ r, Toca (3^(w+4)) 4 r f ∧ r≡indice x [MOD 3^w] := by
  rw [show 3^(w+2)=9*3^w by rw [pow_add,mul_comm];rfl] at a
  obtain ⟨c,p,d⟩ := ajeno.mp a
  rw [add_comm (9*3^w)] at d
  have q : (x+9*3^w)%3≠0 := by omega
  obtain ⟨e,_,b⟩ := corre x (3^w)
  have m : indice (x+9*3^w)≡indice x [MOD 3^w] := by
    rw [b,mul_comm (2^e)]
    exact Nat.add_mul_mod_self_left _ _ _
  have l := m.symm.mul_left' (3^4)
  have k : 3^4*3^w=3^(w+4) := by rw [pow_add,mul_comm]
  rw [k] at l
  rw [←lee u p,←lee u q] at d
  have r := origen u (codigo p).1 (codigo q).1 (by rw [←k];exact bajo p (by omega))
    (by rw [←k];exact bajo q (by omega)) l d
  exact r.elim (fun t=>⟨_,t,Nat.ModEq.refl _⟩) (fun t=>⟨_,t,m⟩)

end CodexBAvocetasCuatroPasosDelIndice
#print axioms CodexBAvocetasCuatroPasosDelIndice.corre
#print axioms CodexBAvocetasCuatroPasosDelIndice.bajo
#print axioms CodexBAvocetasCuatroPasosDelIndice.toca
