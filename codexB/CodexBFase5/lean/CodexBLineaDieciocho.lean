import CodexBLineaTernaria

/- Codex B · Certificado para el último hueco a peso dos.
   Una recta por cada i inicial módulo 1458 da la única posición
   posible de j módulo 3188646, mayor que todo el plazo. -/
namespace CodexBLineaDieciocho
open CodexBVentanaTernaria CodexBArco CodexBCicloTernario CodexBLineaTernaria
open CodexBDosPosiciones
variable {i j r u t a b c : ℕ}

def m := 3^14
def M := 3^20
def h := 93494368
def d := 238960
def p := 1458
def vuelta := 3188646

def par (m i j : ℕ) :=
  decide ((3*eleva m 3 2 i+eleva m 3 2 j)%m=h%m)

theorem correcto (m i j : ℕ) : par m i j=true ↔ Par m h i j := by
  have f (x : ℕ) : x ≡ x%m [MOD m] := (Nat.mod_mod _ _).symm
  simpa only [par,CodexBArco.correcto,decide_eq_true_eq] using
    (show (3*(2^i%m)+2^j%m)%m=h%m ↔ Par m h i j from
      ⟨fun a=>Eq.trans (((f (2^i)).mul_left 3).add (f (2^j))) a,
       fun a=>Eq.trans (Eq.symm (((f (2^i)).mul_left 3).add (f (2^j)))) a⟩)

def libre (i j : ℕ) :=
  if i<j ∧ j<d then !(par M i j) else true

def bloque (i u t : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => libre (i+p*n) ((u+p*t*n)%vuelta) && bloque i u t n

def columna (i u t : ℕ) := par m i u && par m (i+p) (u+p*t) && bloque i u t 164

theorem hecho (q : bloque i u t b=true) (l : a<b) :
    libre (i+p*a) ((u+p*t*a)%vuelta)=true := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [bloque,Bool.and_eq_true] at q
    rcases Nat.eq_or_lt_of_le (show a≤b by omega) with rfl|s
    · exact q.1
    exact ih q.2 s

def Falta (r : ℕ) := ∀ i j, i%p=r → i<j → j<d → ¬Par M h i j

theorem hueco (q : columna r u t=true) : Falta r := by
  intro i j w f l g
  simp only [columna,Bool.and_eq_true,correcto] at q
  let a := i/p
  have z : i=r+p*a := by rw [←w];exact (Nat.mod_add_div i p).symm
  have b : a<164 := by unfold p d at *;omega
  have x := linea (show largo 6∣p by decide) (show largo 6∣p*t from dvd_mul_right p t)
    q.1.1 q.1.2 a
  have y := hecho q.2 b
  rw [←z] at x y
  have e : j=(u+p*t*a)%vuelta := by
    have s : 3*2^i+2^j ≡ h [MOD 3^(13+1)] :=
      Nat.ModEq.of_dvd (show 3^(13+1)∣M by decide) g
    exact distingue (k:=13) (s.trans (Nat.ModEq.symm x)) (by
      change j<3188646;unfold d at l;omega)
  rw [←e,libre,ite_eq_left ⟨f,l⟩,(correcto _ _ _).mpr g] at y
  contradiction

def verifica : ℕ → List (ℕ × ℕ) → Bool
  | _,[] => true
  | r,(u,t)::s => columna r u t && verifica (r+1) s

def Entre (a b : ℕ) := ∀ r, a≤r → r<b → Falta r

theorem tramo {s : List (ℕ × ℕ)} (q : verifica a s=true) : Entre a (a+s.length) := by
  induction s generalizing a with
  | nil => intro r v l;simp at l;omega
  | cons u s ih =>
    obtain ⟨u,t⟩ := u
    simp only [verifica,Bool.and_eq_true] at q
    intro r v l
    rw [List.length_cons] at l
    rcases v.eq_or_lt with e|e
    · exact e ▸ hueco q.1
    exact ih q.2 r (by omega) (by omega)

theorem une (u : Entre a b) (v : Entre b c) : Entre a c :=
  fun r p q=>if e : r<b then u r p e else v r (le_of_not_gt e) q

theorem completo (u : Entre 0 p) : ¬Acierta 18 d h := by
  rintro ⟨j,l,i,t,e⟩
  exact u (i%p) (by omega) (Nat.mod_lt _ (by decide)) i j rfl t l e

end CodexBLineaDieciocho

#print axioms CodexBLineaDieciocho.correcto
#print axioms CodexBLineaDieciocho.hueco
#print axioms CodexBLineaDieciocho.tramo
#print axioms CodexBLineaDieciocho.completo

