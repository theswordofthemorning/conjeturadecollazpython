import CodexBAvocetasLasSalidasDeMaximoLimitado

/- Codex B · R1296 · Avocetas. Los dos índices reducidos de tramos consecutivos determinan el índice inicial. -/
namespace CodexBAvocetasSepararDosPalabrasDeParidades
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElAhorroDelPrimerImpar (bajo)
open CodexBAvocetasLaVentanaDeLasCopias (centro indice cerca)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa corta)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico alcanza)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (aqui salidas)
open CodexBAvocetasLasSalidasDeMaximoLimitado (suaves cantidad)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def parte (j k i : ℕ) : ℕ × ℕ := (i%2^j,iterar j i%2^k)

theorem cancela (a : x%2^j=y%2^j) (b : iterar j x%2^k=iterar j y%2^k) :
    x/2^j≡y/2^j [MOD 2^k] := by
  have f := alzar j (x%2^j) (x/2^j)
  have g := alzar j (y%2^j) (y/2^j)
  rw [Nat.mod_add_div] at f g
  rw [a] at f
  rw [f.1,g.1] at b
  have h : Nat.Coprime (2^k) (3^peso j (y%2^j)) := Nat.Coprime.pow k _ (by decide : Nat.Coprime 2 3)
  exact Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) b)

theorem separa (v : x<2^(j+k)) (w : y<2^(j+k)) (h : parte j k x=parte j k y) :
    x=y := by
  rw [parte,parte,Prod.mk.injEq] at h
  have e : x/2^j%2^k=y/2^j%2^k := cancela h.1 h.2
  rw [pow_add,mul_comm] at v w
  have l : 0<2^j := by positivity
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul l).mpr v),
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul l).mpr w)] at e
  have t := Nat.mod_add_div x (2^j)
  rwa [h.1,e,Nat.mod_add_div,eq_comm] at t

theorem todos (j k : ℕ) :
    (range (2^(j+k))).image (parte j k)=range (2^j) ×ˢ range (2^k) := by
  apply eq_of_subset_of_card_le
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity : 0<2^j)),
      mem_range.mpr (Nat.mod_lt _ (by positivity : 0<2^k))⟩
  have u : Set.InjOn (parte j k) ↑(range (2^(j+k))) :=
    fun _ v _ w=>separa (mem_range.mp v) (mem_range.mp w)
  rw [card_image_of_injOn u,card_product,card_range,card_range,card_range,pow_add]

end CodexBAvocetasSepararDosPalabrasDeParidades
#print axioms CodexBAvocetasSepararDosPalabrasDeParidades.cancela
#print axioms CodexBAvocetasSepararDosPalabrasDeParidades.separa
#print axioms CodexBAvocetasSepararDosPalabrasDeParidades.todos
