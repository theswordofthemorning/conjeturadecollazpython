import CodexBTarjetas45

/- Codex B · El certificado vuelve a la fila 27 y deja fuera la
   fila 28. Cada residuo se cubre antes de 44 o mediante una tarjeta. -/
namespace CodexBValidaTarjetas
open CodexBRutasDeRelevo (Ruta camino modulo recorre tres)
open CodexBPuestoLigero (puesto)
open CodexBTarjetas45 (fichas)
open CodexBMapaDeBits (Mapa pinta origen)
open CodexBSemillaLigera (M)

def cumple (z : ℕ) := puesto 27 z ∨ ∃ a∈fichas, z%3^a.h=a.g
def sirve (h r : ℕ) := fichas.any fun a=>decide (3^a.h ∣ modulo h) && r%3^a.h==a.g

def revisa (h r : ℕ) : Ruta → Bool
| .final p => if p=0 then sirve h r else camino 27 h r p
| .divide a b c =>
  revisa (h+1) r a && revisa (h+1) (r+modulo h) b && revisa (h+1) (r+2*modulo h) c

abbrev Arbol := Mapa (ℕ × Ruta)
def vale : Arbol → Bool
| .hoja x => revisa 0 x.1 x.2
| .une _ u v => vale u && vale v

def izq : Arbol → Arbol
| .hoja x => .hoja x
| .une _ a _ => a
def der : Arbol → Arbol
| .hoja x => .hoja x
| .une _ _ b => b

def pos (x : ℕ × Ruta) := some x.1
def bit (x : ℕ × Ruta) := if revisa 0 x.1 x.2 then some x.1 else none
attribute [local irreducible] fichas
variable {z r h i : ℕ} {m : Arbol}

theorem cubre {u : Ruta} (l : r<modulo h) (a : z ≡ r [MOD modulo h])
    (c : revisa h r u=true) : cumple z := by
  induction u generalizing h r with
  | final p =>
    rw [revisa] at c
    split at c
    · obtain ⟨b,t,g⟩ := List.any_eq_true.mp c
      rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
      exact Or.inr ⟨b,t,Eq.trans (a.of_dvd g.1) g.2⟩
    exact Or.inl (recorre a (by decide : 27≤28) c)
  | divide x y w ih jh kh =>
    rw [revisa,Bool.and_eq_true,Bool.and_eq_true] at c
    rcases tres l a with b|b|b
    · exact ih (h:=h+1) (r:=r) (by rw [modulo];omega) b c.1.1
    · exact jh (h:=h+1) (r:=r+modulo h) (by rw [modulo];omega) b c.1.2
    exact kh (h:=h+1) (r:=r+2*modulo h) (by rw [modulo];omega) b c.2

theorem junta (x : vale (izq m)=true) (y : vale (der m)=true) : vale m=true := by
  cases m with
  | hoja a => exact x
  | une d u v => rw [vale,Bool.and_eq_true];exact ⟨x,y⟩

theorem hace (g : vale m=true) : pinta pos i m=pinta bit i m := by
  induction m generalizing i with
  | hoja a =>
    rw [vale] at g
    rw [pinta,pinta,bit,ite_eq_left g,pos]
  | une d u v ih jh =>
    rw [vale,Bool.and_eq_true] at g
    rw [pinta,pinta,ih g.1,jh g.2]

theorem saca (g : vale m=true) (b : (pinta pos 0 m).testBit (z%M)=true) :
    cumple z := by
  rw [hace g] at b
  obtain ⟨⟨r,t⟩,u⟩ := origen b
  simp only [bit] at u
  split at u
  · rename_i v
    have e := Option.some.inj u
    subst r
    exact cubre (h:=0) (Nat.mod_lt _ (by decide : 0<M)) (Nat.mod_mod z M).symm v
  contradiction

end CodexBValidaTarjetas
#print axioms CodexBValidaTarjetas.cubre
#print axioms CodexBValidaTarjetas.junta
#print axioms CodexBValidaTarjetas.saca
