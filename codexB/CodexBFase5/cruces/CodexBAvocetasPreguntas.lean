import CodexBAvocetasFranjas

/- Codex B · R639 · Avocetas. La respuesta de una clase es un bit invariante. Se pueden aislar y sumar las filas elegidas. -/
namespace CodexBAvocetasPreguntas
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasColumnas
open CodexBAvocetasFranjas
open CodexBTodasLasClasesEnCadaLinea (linea)
open IgualdadIdentitaria (Identicos Collatz identicos_refl identicos_trans identicos_symm)
open scoped Classical

noncomputable def marca (x : ℕ) : Fila := fun y => decide (Identicos x y)

def numero (a m d i p : ℕ) := linea a m (2^d*p+i)
def suma (F G : Tabla) : Tabla := fun j i => F j i ^^ G j i
def sola (p : ℕ) (f : Fila) : Tabla := fun j i => if j=p then f i else false

variable {f : Fila} {F G : Tabla} {a m d i n p x y z : ℕ}

theorem si (x y : ℕ) : marca x y = true ↔ Identicos x y := by simp [marca]

theorem conserva (x : ℕ) : Respeta (marca x) := by
  intro a b h
  apply Bool.eq_iff_iff.mpr
  rw [si,si]
  exact ⟨fun g=>identicos_trans g h,fun g=>identicos_trans g (identicos_symm h)⟩

theorem separa (g : ¬Collatz) (v : 0<x) : Distingue (marca x) := by
  obtain ⟨y,u,b⟩ := CodexBNingunPrefijoDecideLaClase.distinta g x
  exact ⟨x,v,y,u,fun t=>b ((si ..).mp (t ▸ (si x x).mpr (identicos_refl x) : marca x y=true))⟩

theorem une (t : Invariantes F) (h : Invariantes G) : Invariantes (suma F G) := by
  intro j x y u
  unfold suma
  rw [t j u,h j u]

theorem respeta (p : ℕ) (h : Respeta f) : Invariantes (sola p f) := by
  intro j x y u
  unfold sola
  rw [h u]

theorem lineal (n r i : ℕ) (F G : Tabla) :
    lee n (suma F G) r i = (lee n F r i ^^ lee n G r i) := by
  induction n generalizing F G i with
  | zero => rfl
  | succ n ih =>
    rw [paso,paso n F,paso n G,show sigue (suma F G)=suma (sigue F) (sigue G) from rfl,ih]
    exact cruza ..

theorem vacia (n r i : ℕ) : lee n (fun _ _=>false) r i=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [paso,Bool.false_xor]
    exact ih (i+r)

theorem aislada (h : p≤n) (r i : ℕ) (f : Fila) :
    lee n (sola p f) r i = f (r*p+i) := by
  induction n generalizing p i with
  | zero =>
    rw [show p=0 by omega,mul_zero,zero_add];rfl
  | succ n ih =>
    rw [paso]
    cases p with
    | zero =>
      have w : sigue (sola 0 f) = fun _ _=>false := by funext j i; simp [sigue,sola]
      rw [w,vacia,Bool.xor_false,mul_zero,zero_add];rfl
    | succ p =>
      have w : sigue (sola (p+1) f) = sola p f := by funext j i; simp [sigue,sola]
      rw [w,ih (by omega),show sola (p+1) f 0 i=false by simp [sola],Bool.false_xor]
      rw [Nat.mul_succ,add_assoc,add_comm r i]

theorem elegido (h : p≤n) (d i a m : ℕ) (f : Fila) :
    lee n (lectura a m (sola p f)) (2^d) i = f (numero a m d i p) := by
  have e : lectura a m (sola p f)=sola p (fun z=>f (linea a m z)) := rfl
  rw [e,aislada h];rfl

theorem suma_leida (a m n d i : ℕ) (F G : Tabla) :
    lee n (lectura a m (suma F G)) (2^d) i =
      (lee n (lectura a m F) (2^d) i ^^ lee n (lectura a m G) (2^d) i) :=
  lineal n (2^d) i (lectura a m F) (lectura a m G)

end CodexBAvocetasPreguntas
#print axioms CodexBAvocetasPreguntas.si
#print axioms CodexBAvocetasPreguntas.conserva
#print axioms CodexBAvocetasPreguntas.separa
#print axioms CodexBAvocetasPreguntas.une
#print axioms CodexBAvocetasPreguntas.respeta
#print axioms CodexBAvocetasPreguntas.lineal
#print axioms CodexBAvocetasPreguntas.vacia
#print axioms CodexBAvocetasPreguntas.aislada
#print axioms CodexBAvocetasPreguntas.elegido
#print axioms CodexBAvocetasPreguntas.suma_leida
