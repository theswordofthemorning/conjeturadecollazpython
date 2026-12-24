import CodexBAvocetasVentana

/- Codex B · R636 · Avocetas. Cada pregunta por una clase viaja intacta entre bases. Las sumas binarias también se pueden mover en bloque. -/
namespace CodexBAvocetasColumnas
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasEscalas
open CodexBAvocetasVentana
open IgualdadIdentitaria (Identicos)
open CodexBTrazo (Trazo)
open CodexBUnaFranjaParaTodosLosPrefijos (levanta)
open CodexBUnSufijoBinarioEsUnSufijoTernario (borra escribe)
open Salidas (iterar)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Respeta (f : Fila) := ∀ {x y}, Identicos x y → f x=f y
def Invariantes (F : Tabla) := ∀ j, Respeta (F j)
def Distingue (f : Fila) := ∃ x>0, ∃ y>0, f x≠f y

def Binaria (n m : ℕ) (F : Tabla) :=
  ∀ d i, 0 < i → i<2^d → lee n F (2^d*m) i=false

def Ternaria (n m : ℕ) (F : Tabla) :=
  ∀ w y, y%3≠0 → y<3^w → lee n F (3^w*m) y=false

def unidades (F : Tabla) : Tabla := fun j i => F j (3*i+1)

variable {n m i t u v r d w y : ℕ} {F G : Tabla}

theorem igual (h : ∀ j≤n, F j (r*j+i)=G j (u*j+t)) :
    lee n F r i=lee n G u t := by
  induction n generalizing F G i t with
  | zero => simpa only [lee,mul_zero,zero_add] using h 0 le_rfl
  | succ n ih =>
    rw [paso,paso n G,show F 0 i=G 0 t by simpa only [mul_zero,zero_add] using h 0 (by omega)]
    congr 1
    apply ih
    intro j a
    simpa only [sigue,Nat.mul_succ,add_assoc,add_comm r i,add_comm u t] using h (j+1) (by omega)

theorem transporte (h : Invariantes F) (e : Trazo d w i y) (n m b : ℕ) :
    lee n F (2^d*m) (2^d*b+i) = lee n F (3^w*m) (3^w*b+y) := by
  apply igual
  intro j _
  rw [show 2^d*m*j+(2^d*b+i)=2^d*(m*j+b)+i by ring,
      show 3^w*m*j+(3^w*b+y)=3^w*(m*j+b)+y by ring]
  exact h j ((CodexBIdentidad.shortcut ..).mpr
    ⟨d,0,by rw [(levanta e (m*j+b)).1,iterar]⟩)

theorem columnas (h : Invariantes F) (e : Trazo d w i y) (n m : ℕ) :
    lee n F (2^d*m) i = lee n F (3^w*m) y := by
  simpa only [mul_zero,zero_add] using transporte h e n m 0

theorem conversion (h : Invariantes F) : Binaria n m F ↔ Ternaria n m F := by
  constructor
  · intro p w y u v
    obtain ⟨i,a,b,e⟩ := escribe u v
    rw [←columnas h e]
    exact p _ _ a b
  intro p d i a b
  obtain ⟨u,v⟩ := borra a b
  rw [columnas h (show Trazo d (peso d i) i (iterar d i) from ⟨rfl,rfl⟩)]
  exact p _ _ u v

theorem avanza (g : Binaria n m F) (v : t<2^u) (p : 0 < i) (e : i<2^d) :
    lee n F (2^d*(2^u*m)) (2^d*t+i)=false := by
  have b := g (d+u) (2^d*t+i) (by omega)
    (by rw [pow_add]; exact CodexBLaIgualdadPasaATodasLasEscalasMixtas.cabe_sufijo v e)
  rwa [pow_add,mul_assoc] at b

theorem escalas (h : Invariantes F) (g : Binaria n m F) : Relacion n m (unidades F) := by
  rintro s ⟨u,w,rfl⟩ i b
  let t := i/3^w
  let z := i%3^w
  have l : t<2^u := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^w)).mpr b
  have c : z<3^w := Nat.mod_lt _ (by positivity)
  have e : (3*z+1)%3≠0 := by omega
  have a : 3*z+1<3^(w+1) := by rw [pow_succ];omega
  obtain ⟨v,p,q,r⟩ := escribe e a
  have d := avanza g l p q
  rw [transporte h r] at d
  refine Eq.trans (igual ?_) d
  intro j _
  unfold unidades
  congr 1
  have eq : i=3^w*t+z := (Nat.div_add_mod i (3^w)).symm
  rw [eq,pow_succ]
  ring

end CodexBAvocetasColumnas
#print axioms CodexBAvocetasColumnas.igual
#print axioms CodexBAvocetasColumnas.transporte
#print axioms CodexBAvocetasColumnas.columnas
#print axioms CodexBAvocetasColumnas.conversion
#print axioms CodexBAvocetasColumnas.avanza
#print axioms CodexBAvocetasColumnas.escalas
