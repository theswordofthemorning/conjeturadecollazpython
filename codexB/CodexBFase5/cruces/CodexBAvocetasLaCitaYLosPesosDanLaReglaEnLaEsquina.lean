import CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj

/- Codex B · R2105 · Avocetas. Las dos pendientes del certificado
se obtienen de una cita, los pesos y la desigualdad de precios.
Se admiten tanto relojes largos del socio como relojes nulos. -/
namespace CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)

variable {x y d k J U w p : ℕ}

theorem orden (l : d≤J) (a : p≤U+w) (h : 2^k*3^w≤2^d*3^p) :
    2^(J-d+k)*3^(U+w-p) ≤ modulo J U := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^w by positivity)
  calc
    _ = 2^(J-d)*3^(U+w-p)*(2^k*3^w) := by rw [pow_add];ring
    _ ≤ 2^(J-d)*3^(U+w-p)*(2^d*3^p) := Nat.mul_le_mul_left _ h
    _ = 2^(J-d+d)*3^(U+w-p+p) := by rw [pow_add,pow_add];ring
    _ = 3^w*modulo J U := by
      rw [Nat.sub_add_cancel l,Nat.sub_add_cancel a,pow_add,modulo]
      ring

theorem regla (l : d≤J) (a : p≤U+w) (h : 2^k*3^w≤2^d*3^p)
    (r : 0<y) (v : y<x) (e : iterar k y=iterar d x) (i : peso d x=w) (j : peso k y=p) :
    Unica x J U := by
  refine ⟨d,l,k,y,2^(J-d+k)*3^(U+w-p),fun t=>⟨by omega,
    Nat.add_lt_add_of_lt_of_le v (Nat.mul_le_mul_right t (orden l a h)),?_⟩⟩
  have f : modulo J U=2^d*(2^(J-d)*3^U) := by
    rw [modulo,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le l]
  have g : 2^(J-d+k)=2^k*2^(J-d) := by rw [Nat.add_comm,pow_add]
  rw [f,g,mul_assoc (2^k),mul_assoc (2^k),mul_assoc (2^d),
    (alzar ..).1,(alzar ..).1,e,i,j]
  congr 1
  calc
    _ = 3^(p+(U+w-p))*(2^(J-d)*t) := by rw [pow_add];ring
    _ = _ := by rw [Nat.add_sub_of_le a,pow_add];ring

theorem ejemplo : Unica 16680846887871 16 4 := by
  apply regla (d:=8) (k:=14) (p:=11) (w:=7) (y:=13179928405231) <;> decide +kernel

end CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina
#print axioms CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina.orden
#print axioms CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina.regla
#print axioms CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina.ejemplo
