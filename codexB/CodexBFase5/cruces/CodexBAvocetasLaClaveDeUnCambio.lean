import CodexBAvocetasCuatroPasosDelIndice

/- Codex B · R964 · Avocetas. Se anota el piso de la unidad, el exponente binario, el paso y la comparación rota. Ninguna clave común puede explicar dos unidades distintas. -/
namespace CodexBAvocetasLaClaveDeUnCambio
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
open CodexBAvocetasCuatroPasosDelIndice (toca)

abbrev Clave := ℕ × ℕ × ℕ × ℕ

def claves (w : ℕ) (f : Fila) := (range 27) ×ˢ (range 6) ×ˢ (range 5) ×ˢ rotas (3^(w+4)) f

def explica (w x : ℕ) (c : Clave) :=
  x/3^w=c.1 ∧ 2^c.2.1*x+1=9*indice x ∧
  ∃ r, r≡indice x [MOD 3^w] ∧ 3^c.2.2.1*r≡2^c.2.2.1*c.2.2.2 [MOD 3^(w+4)]

theorem existe (u : Respeta f) (a : x∈ajenos (3^(w+2)) f) :
    ∃ c∈claves w f, explica w x c := by
  obtain ⟨r,⟨i,s,y,t,h⟩,b⟩ := toca u a
  obtain ⟨l,p,_⟩ := ajeno.mp a
  obtain ⟨q,e,v,m⟩ := codigo p
  have j : x/3^w<27 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_add] at l
    omega
  refine ⟨(x/3^w,e,i,y),?_,rfl,?_,r,b,h⟩
  · simp only [claves,mem_product,mem_range]
    exact ⟨j,by omega,by omega,t⟩
  change 2^e*x+1=9*indice x
  omega

theorem misma {c : Clave} (a : c∈claves w f) (v : explica w x c) (l : explica w y c) :
    x=y := by
  obtain ⟨d,e,i,z⟩ := c
  simp only [claves,mem_product,mem_range] at a
  obtain ⟨_,_,t,_⟩ := a
  obtain ⟨px,hx,r,mx,vx⟩ := v
  obtain ⟨py,hy,n,my,vy⟩ := l
  have dv : 3^i*3^w∣3^(w+4) := by
    rw [←pow_add]
    exact pow_dvd_pow 3 (by omega)
  have q : 3^i*r≡3^i*n [MOD 3^i*3^w] := (vx.trans vy.symm).of_dvd dv
  have m : r≡n [MOD 3^w] := Nat.ModEq.mul_left_cancel' (by positivity) q
  have p := (mx.symm.trans (m.trans my)).mul_left 9
  rw [←hx,←hy] at p
  have j : x%3^w=y%3^w := (p.add_right_cancel' 1).cancel_left_of_coprime (dos_potencias w e)
  have a := Nat.div_add_mod x (3^w)
  rw [px,←py,j,Nat.div_add_mod] at a
  exact a.symm

end CodexBAvocetasLaClaveDeUnCambio
#print axioms CodexBAvocetasLaClaveDeUnCambio.existe
#print axioms CodexBAvocetasLaClaveDeUnCambio.misma
