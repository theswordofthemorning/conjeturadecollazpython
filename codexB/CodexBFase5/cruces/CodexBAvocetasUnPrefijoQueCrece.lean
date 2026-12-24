import CodexBAvocetasUnIntervaloDesdeUnResiduo

/- Codex B · R993 · Avocetas. A altura 4P con P igual a tres a la longitud del prefijo ya se resuelven todos los positivos hasta 27 por dos elevado a P tercios. Se permite elegir un resto y crecer en longitud. -/
namespace CodexBAvocetasUnPrefijoQueCrece
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
def ancho (l : ℕ) := 4*3^l-l

theorem nivel (l : ℕ) : l+ancho l=4*3^l := by
  have h := Nat.lt_pow_self (by decide : 1<3) (n:=l)
  unfold ancho
  omega

theorem margen (n : ℕ) :
    2^(6*3^(n+1))*2^(3^n)<3^(4*3^(n+1)) := by
  rw [←pow_add,pow_succ' 3 n,show 6*(3*3^n)+3^n=19*3^n by omega,
    show 4*(3*3^n)=12*3^n by omega,pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 2^19<3^12) (by positivity)

theorem gana (p : a%3≠0) (e : prueba pareja a (n+1) (ancho (n+1)) q=true)
    (v : 0<x) (b : x≤27*2^(3^n)) : LlegaA1 x := by
  apply intervalo (by omega) p e v
  rw [nivel]
  apply (Nat.mul_le_mul_left _ b).trans_lt
  rw [mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (margen n) (by decide)

def Comprobable (P : ℕ → ℕ → ℕ → Bool) :=
  ∀ H, ∃ n≥H, ∃ a<3^(n+1), a%3≠0 ∧ ∃ q, prueba P a (n+1) (ancho (n+1)) q=true

theorem comprueba (g : Collatz) : Comprobable dos := by
  intro H
  obtain ⟨q,v⟩ := (veinte (H+1+ancho (H+1))).mpr (fun x p _=>g x p)
  exact ⟨H,le_rfl,1,one_lt_pow₀ (by decide) (by omega),by decide,q,
    pasa (by omega) (by decide) v⟩

theorem primera (h : Comprobable pareja) : Collatz := by
  intro x p
  obtain ⟨n,b,a,_,s,q,v⟩ := h x
  have r := Nat.lt_pow_self (by decide : 1<3) (n:=n)
  have t := Nat.lt_pow_self (by decide : 1<2) (n:=3^n)
  exact gana s v p (by omega)

theorem equivalencia : (Collatz ↔ Comprobable dos) ∧ (Collatz ↔ Comprobable pareja) := by
  have t : Comprobable dos → Comprobable pareja := by
    intro h H
    obtain ⟨n,b,a,r,p,q,v⟩ := h H
    exact ⟨n,b,a,r,p,q,reduce v⟩
  exact ⟨⟨comprueba,fun h=>primera (t h)⟩,⟨fun g=>t (comprueba g),primera⟩⟩

end CodexBAvocetasUnPrefijoQueCrece
#print axioms CodexBAvocetasUnPrefijoQueCrece.nivel
#print axioms CodexBAvocetasUnPrefijoQueCrece.margen
#print axioms CodexBAvocetasUnPrefijoQueCrece.gana
#print axioms CodexBAvocetasUnPrefijoQueCrece.comprueba
#print axioms CodexBAvocetasUnPrefijoQueCrece.primera
#print axioms CodexBAvocetasUnPrefijoQueCrece.equivalencia
