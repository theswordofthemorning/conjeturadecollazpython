import CodexBCubiertasDeFila

/- Codex B · La misma palabra admite una cuenta en bits a la
   entrada y otra en tritos a la salida. El exponente común de
   tritos puede tomarse igual a la parte entera de 23*n/2. -/
namespace CodexBCambioDeBase
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBPalabrasDeRed CodexBPalabrasReales CodexBFilasPorClase
open CodexBDosRestosDeFila CodexBCubiertasDeFila CodexBExcesoDeTexto
open CodexBCuentaEnUnaVuelta (conjunto por_padre)
open CodexBFilasDeLectura (total)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres extra palabras filas
variable {i j r s n k x y z : ℕ} {L : List Pieza} {a : ℕ → Bool} {m : Fila}

def altura (n : ℕ) := 23*n/2
def binario (n k : ℕ) := 589824*(2^(14*n)*k)
def ternario (n k : ℕ) := 589824*(3^altura n*k)

theorem ancho (g : lee L x y) : 2*total L≤23*largo L := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨z,p,q⟩ : ∃ z, enlace d x z ∧ lee L z y := g
    have b := CodexBBandaDeCatorce.precioMax p
    have m := ih q
    rw [total,largo];omega

theorem precio (g : m∈filas a n i) :
    total m.2=9*n+exceso m.2 ∧ total m.2≤altura n := by
  obtain ⟨r,K⟩ := m
  obtain ⟨p,_,h⟩ := datos g
  obtain ⟨_,f,x,y,_,e,_⟩ := (exactas p).mp h
  have l := ancho e
  rw [f] at l
  exact ⟨valor p h,by change total K≤23*n/2;omega⟩

theorem ternaria (g : m∈filas a n i) (k : ℕ) :
    (conjunto (llega m) (ternario n k)).card=3^(altura n-total m.2)*k := by
  have h := destino g (3^(altura n-total m.2)*k)
  rwa [←mul_assoc (3^_) (3^_),←pow_add,Nat.add_sub_of_le (precio g).2] at h

theorem factor (g : m∈filas a n i) (k : ℕ) :
    ((conjunto (llega m) (ternario n k)).card:ℚ)=
      (1/3:ℚ)^exceso m.2*(3^(altura n-9*n)*k) := by
  obtain ⟨p,l⟩ := precio g
  have h : exceso m.2≤altura n-9*n := by omega
  rw [ternaria g,p,show altura n-(9*n+exceso m.2)=altura n-9*n-exceso m.2 by omega,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_sub₀ (3:ℚ) (by decide) h,
      one_div,inv_pow]
  ring

noncomputable def inicios (a : ℕ → Bool) (n i k : ℕ) :=
    conjunto (fun x=>∃ m∈filas a n i, sale m x) (binario n k)
noncomputable def finales (a : ℕ → Bool) (n i k : ℕ) :=
    conjunto (fun y=>∃ m∈filas a n i, llega m y) (ternario n k)

theorem ida (a : ℕ → Bool) (n i k : ℕ) :
    (inicios a n i k).card=(filas a n i).length*k := by
  have h : (filas a n i).map (fun m=>(conjunto (sale m) (binario n k)).card)=
      (filas a n i).map (fun _=>k) := List.map_congr_left (fun _ g=>origen g k)
  rw [inicios,CodexBCuentaEnUnaVuelta.union sale (binario n k) (filas a n i) (CodexBFilasPorClase.distintas _ _ _)
    (fun _ p _ q _ u v=>(unica_ida p q u v).2),h,List.map_const',
    List.sum_replicate,smul_eq_mul]

theorem vuelta (a : ℕ → Bool) (n i k : ℕ) :
    ((finales a n i k).card:ℚ)=porClase (1/3:ℚ) a n i*(3^(altura n-9*n)*k) := by
  rw [finales,CodexBCuentaEnUnaVuelta.union llega (ternario n k) (filas a n i) (CodexBFilasPorClase.distintas _ _ _)
    (fun _ p _ q _ u v=>(unica_vuelta p q u v).2),Nat.cast_list_sum,List.map_map,
    ←suma,←List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left (fun _ g=>factor g k))

end CodexBCambioDeBase
#print axioms CodexBCambioDeBase.ancho
#print axioms CodexBCambioDeBase.precio
#print axioms CodexBCambioDeBase.factor
#print axioms CodexBCambioDeBase.ida
#print axioms CodexBCambioDeBase.vuelta
