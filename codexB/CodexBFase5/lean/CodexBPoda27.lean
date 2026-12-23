import CodexBCertificadoPeso

/- Codex B · El cambio de 1171 a 1130 lo decide el récord de
   pendiente en el mismo árbol físico de 4616. Orden de las entradas
   por el precio, y por el entero de origen en caso de empate. -/
namespace CodexBPoda27
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
open CodexBPodaRecord CodexBPrecioTecho CodexBCertificadoPeso CodexBBarrera27 CodexBRectas

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem peso_maximo : Acota 4615 49 ∧ Llega 4615 77 2713 ∧ peso 77 2713=49 := by
  refine ⟨acota (d:=78) (by decide +kernel),?_,by decide +kernel⟩
  exact pasa (x:=⟨2713,0⟩) (b:=⟨4615,0⟩) (y:=⟨4616,0⟩)
    (n:=77) (by decide +kernel) 0

def copia (i x t : ℕ) := x+paso 50 i x*(2^14*t)

theorem forma (t : ℕ) : valor cumbre t-1=4615+3^50*(2^14*t) := by
  change 4616+2^14*3^50*t-1=_
  rw [mul_comm (2^14),mul_assoc]
  omega

theorem escala {t : ℕ} (v : 0<t) : 4615<3^(50-49)*(2^14*t) := by
  norm_num
  omega

theorem quedan {t : ℕ} (v : 0<t) (i u : ℕ) :
    Llega (valor cumbre t-1) i u ↔ ∃ x, Entrada 4615 i x ∧ u=copia i x t := by
  rw [forma]
  exact solo_records peso_maximo.1 (by decide) (escala v)

theorem orden {t i j x y : ℕ} (v : 0<t) (a : Llega 4615 i x) (b : Llega 4615 j y) :
    copia j y t < copia i x t ↔ Mejora x i y j :=
  CodexBOrdenPoda.arbol peso_maximo.1 (by decide) (escala v) a b

end CodexBPoda27

#print axioms CodexBPoda27.peso_maximo
#print axioms CodexBPoda27.quedan
#print axioms CodexBPoda27.orden
