import CodexBAvocetasRitmo

/- Codex B · R632 · Avocetas. Al comparar dos escalas se elimina una fila y se conserva una diferencia de las restantes. -/
namespace CodexBAvocetasEliminacion
open CodexBAvocetasDiferencias

abbrev Tabla := ℕ → Fila
def sigue {α : Type} (f : ℕ → α) := fun i : ℕ => f (i+1)
def tras (u : ℕ) (f : Fila) : Fila := fun i => f (u+i)

-- En cada columna se suma módulo dos el bit de la fila j en la posición i+r*j.
def lee : ℕ → Tabla → ℕ → Fila
  | 0, F, _ => F 0
  | n+1, F, r => fun i => F 0 i ^^ lee n (sigue F) r (i+r)

def cociente (n : ℕ) (F : Tabla) (s : ℕ) : Tabla :=
  fun j => lee (n-j) (fun k => F (k+(j+1))) s

theorem origen (n : ℕ) (F : Tabla) (s : ℕ) :
    cociente n F s 0 = lee n (sigue F) s := by
  simp only [cociente,Nat.sub_zero]; rfl

theorem siguiente (n : ℕ) (F : Tabla) (s : ℕ) :
    sigue (cociente (n+1) F s) = cociente n (sigue F) s := by
  funext j
  simp only [sigue,cociente,Nat.succ_sub_succ_eq_sub,add_assoc]

theorem ultimo (n : ℕ) (F : Tabla) (s : ℕ) :
    cociente n F s n = F (n+1) := by
  simp only [cociente,Nat.sub_self,lee,zero_add]

theorem cancela (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by
  rw [cruza,Bool.xor_self,Bool.false_xor]

theorem reparte (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((b ^^ d) ^^ (a ^^ c)) := by
  rw [cruza,Bool.xor_comm]

theorem paso (n : ℕ) (F : Tabla) (r i : ℕ) :
    lee (n+1) F r i = (F 0 i ^^ lee n (sigue F) r (i+r)) := rfl

theorem division (n : ℕ) (F : Tabla) (s r i : ℕ) :
    (lee (n+1) F r i ^^ lee (n+1) F s i) =
    (lee n (cociente n F s) r (i+r) ^^ lee n (cociente n F s) r (i+s)) := by
  induction n generalizing F i with
  | zero =>
    simp only [lee,origen,cancela]
  | succ n ih =>
    rw [paso (n+1) F r, paso (n+1) F s, cancela]
    rw [paso n (cociente (n+1) F s) r (i+r),paso n (cociente (n+1) F s) r (i+s),origen,siguiente,reparte]
    rw [show i+s+r=i+r+s by omega,←ih]
    rw [←Bool.xor_assoc, Bool.xor_assoc _ _ (lee (n+1) (sigue F) s (i+r)),
      Bool.xor_self,Bool.xor_false]

theorem elimina {n s r N : ℕ} {F : Tabla} (v : s≤r)
    (a : ∀ i<N, lee (n+1) F s i=false) (b : ∀ i<N, lee (n+1) F r i=false) :
    Nula [r-s] (tras s (lee n (cociente n F s) r)) N := by
  intro i u
  have w := division n F s r i
  have h : i<N := by omega
  rw [a i h,b i h,Bool.xor_self] at w
  simp only [cadena,dif,tras]
  rw [show s+(i+(r-s))=i+r by omega,add_comm s i]
  exact w.symm

theorem desplaza (n u : ℕ) (F : Tabla) (r : ℕ) :
    lee n (fun j => tras u (F j)) r = tras u (lee n F r) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [lee,show sigue (fun j=>tras u (F j))=(fun j=>tras u (sigue F j)) from rfl,ih]
    simp only [tras,lee,add_assoc]

theorem diferencia (n a : ℕ) (F : Tabla) (r : ℕ) :
    lee n (fun j => dif a (F j)) r = dif a (lee n F r) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [lee,show sigue (fun j=>dif a (F j))=(fun j=>dif a (sigue F j)) from rfl,ih]
    simp only [dif,lee]
    rw [show i+r+a=i+a+r by omega,cruza]

theorem actua (l : List ℕ) (n : ℕ) (F : Tabla) (r : ℕ) :
    lee n (fun j => cadena l (F j)) r = cadena l (lee n F r) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    change lee n (fun j=>cadena l (dif a (F j))) r = _
    rw [ih (fun j=>dif a (F j)),diferencia,cadena]

theorem corre (l : List ℕ) (u : ℕ) (f : Fila) :
    tras u (cadena l f) = cadena l (tras u f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [cadena,cadena,ih]
    congr 1
    funext i
    simp only [tras,dif,add_assoc]

end CodexBAvocetasEliminacion
#print axioms CodexBAvocetasEliminacion.origen
#print axioms CodexBAvocetasEliminacion.siguiente
#print axioms CodexBAvocetasEliminacion.ultimo
#print axioms CodexBAvocetasEliminacion.cancela
#print axioms CodexBAvocetasEliminacion.reparte
#print axioms CodexBAvocetasEliminacion.paso
#print axioms CodexBAvocetasEliminacion.division
#print axioms CodexBAvocetasEliminacion.elimina
#print axioms CodexBAvocetasEliminacion.desplaza
#print axioms CodexBAvocetasEliminacion.diferencia
#print axioms CodexBAvocetasEliminacion.actua
#print axioms CodexBAvocetasEliminacion.corre
