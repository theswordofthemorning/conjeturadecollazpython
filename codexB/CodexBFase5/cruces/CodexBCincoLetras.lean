import CodexBPeriodoDelPlano

/- Codex B · R182. Los dos sitios de Vicuñas se dividen en
   cinco letras. La letra de origen y el tipo de destino
   recuperan la fila de la tabla, incluidos los dos relojes. -/
namespace CodexBCincoLetras
open CodexBTodasLasUniones (Sitio)
set_option maxHeartbeats 1900000

inductive Letra where
  | A | B | C | D | E
  deriving DecidableEq, Repr

inductive Fila where
  | a2 | a8 | b8 | c2 | c8 | d2 | d8 | e2
  deriving DecidableEq, Repr

instance : Fintype Letra :=
  ⟨{.A,.B,.C,.D,.E},by intro a;cases a <;> decide⟩
instance : Fintype Fila :=
  ⟨{.a2,.a8,.b8,.c2,.c8,.d2,.d8,.e2},by intro f;cases f <;> decide⟩

structure Datos where
  letra : Letra
  fin : ℕ
  base : ℕ
  pasos : ℕ
  unos : ℕ
  llegada : ℕ

def tipo : Letra → ℕ
  | .A | .B | .C => 2
  | .D | .E => 8

def tabla : Fila → Datos
  | .a2 => ⟨.A,2,2,2,1,2⟩
  | .a8 => ⟨.A,8,11,1,1,17⟩
  | .b8 => ⟨.B,8,20,3,1,8⟩
  | .c2 => ⟨.C,2,56,4,1,11⟩
  | .c8 => ⟨.C,8,128,4,0,8⟩
  | .d2 => ⟨.D,2,26,2,1,20⟩
  | .d8 => ⟨.D,8,17,1,1,26⟩
  | .e2 => ⟨.E,2,8,2,0,2⟩

def lee (z : ℕ) : Letra :=
  if z%9=2 then
    if z%4≠0 then .A else if z%8≠0 then .B else .C
  else if z%4≠0 then .D else .E

def fila (z : ℕ) : Fila :=
  if z%9=2 then
    if z%2≠0 then .a8 else if z%4≠0 then .a2 else
    if z%8≠0 then .b8 else if z%16≠0 then .c2 else .c8
  else if z%2≠0 then .d8 else if z%4≠0 then .d2 else .e2

def inicio (f : Fila) (n : ℕ) :=
  (tabla f).base+9*2^(tabla f).pasos*n
def fin (f : Fila) (n : ℕ) :=
  (tabla f).llegada+9*3^(tabla f).unos*n

def pos : Letra → ℕ
  | .A => 0
  | .C => 1
  | .D => 2
  | .B | .E => 3

def numero : Letra → ℕ
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4

def admite (a b : Letra) := (a≠.B ∨ tipo b=8) ∧ (a≠.E ∨ tipo b=2)
instance (a b : Letra) : Decidable (admite a b) := by unfold admite;infer_instance

theorem clases (a : Letra) : tipo a=2 ∨ tipo a=8 := by cases a <;> decide

theorem de_sitio {z : ℕ} (p : Sitio z) : tipo (lee z)=z%9 := by
  unfold lee
  split_ifs <;> simp only [tipo] <;> unfold Sitio at p <;> omega

theorem cotas (f : Fila) :
    0<(tabla f).pasos ∧ (tabla f).pasos≤4 ∧ (tabla f).unos≤1 ∧
    (tabla f).base<9*2^(tabla f).pasos ∧
    (tabla f).llegada<9*3^(tabla f).unos := by cases f <;> decide

theorem cuatro (b : Letra) (k : ℕ) (h : k<4) :
    ∃ f, (tabla f).fin=tipo b ∧ pos (tabla f).letra=k := by
  have t : ∀ a : Letra, ∀ i : Fin 4, ∃ f,
      (tabla f).fin=tipo a ∧ pos (tabla f).letra = i.val := by decide +kernel
  exact t b ⟨k,h⟩

theorem identifica (f g : Fila) (a : (tabla f).fin=(tabla g).fin)
    (p : pos (tabla f).letra=pos (tabla g).letra) : f=g := by
  have t : ∀ i j : Fila, (tabla i).fin=(tabla j).fin →
      pos (tabla i).letra=pos (tabla j).letra → i=j := by decide +kernel
  exact t f g a p

theorem permitida (a b : Letra) :
    admite a b ↔ ∃ f, (tabla f).letra=a ∧ (tabla f).fin=tipo b := by
  cases a <;> cases b <;> decide +kernel

end CodexBCincoLetras
#print axioms CodexBCincoLetras.de_sitio
#print axioms CodexBCincoLetras.cotas
#print axioms CodexBCincoLetras.cuatro
#print axioms CodexBCincoLetras.identifica
#print axioms CodexBCincoLetras.permitida
