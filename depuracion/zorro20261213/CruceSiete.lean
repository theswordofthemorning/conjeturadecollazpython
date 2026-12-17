/- Dos pares de la fila 19 unidos por sus extremos derechos. -/
import RelevoSiete

namespace CruceSiete
open Salidas Copa RelevoSiete
open TresUnos (trans trasladar)
open SaltoTrece (vuelta)

def K (m : Nat) := 64*m-1
def L (m : Nat) := 384*m-2

theorem tres {m : Nat} (hm : 0<m) :
    (iterar 2 (128*m-1)=288*m-1 ∧ iterar 1 (9*K m+7)=288*m-1) ∧
    (iterar 2 (144*m-1)=324*m-1 ∧ iterar 5 (9*L m+7)=324*m-1) ∧
    (iterar 6 (81*K m+64)=19683*m-61 ∧ iterar 7 (81*L m+64)=19683*m-61) := by
  unfold K L
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [show 128*(n+1)-1=127+2^2*(32*n) by omega, trasladar]
    change 287+9*(32*n)=_
    omega
  · exact paso _ (by omega)
  · rw [show 144*(n+1)-1=143+2^2*(36*n) by omega, trasladar]
    change 323+9*(36*n)=_
    omega
  · rw [show 9*(384*(n+1)-2)+7=3445+2^5*(108*n) by omega, trasladar]
    change 323+3*(108*n)=_
    omega
  · rw [show 81*(64*(n+1)-1)+64=5167+2^6*(81*n) by omega, trasladar]
    change 19622+243*(81*n)=_
    omega
  · rw [show 81*(384*(n+1)-2)+64=31006+2^7*(243*n) by omega, trasladar]
    change 19622+81*(243*n)=_
    omega

def Ruta (t d m : Nat) := ∃ v, 9*t+8=2^d*(128*v) ∧ m=3^d*v

theorem sitios {t d m : Nat} (h : Ruta t d m) :
    iterar (d+2) (9*t+7)=iterar 1 (9*K m+7) ∧
    iterar (d+5) (81*t+64)=iterar 5 (9*L m+7) ∧
    iterar 6 (81*K m+64)=iterar 7 (81*L m+64) := by
  obtain ⟨v,e,rfl⟩ := h
  have hv : 0<v := by
    apply Nat.pos_of_ne_zero
    intro f
    rw [f,Nat.mul_zero] at e
    omega
  have pos : 0<3^d*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  obtain ⟨⟨a,b⟩,⟨c,f⟩,⟨g,j⟩⟩ := tres pos
  have u := Triangulo.racha d (9*t+7) (128*v) (by omega)
  rw [Nat.mul_left_comm] at u
  have y : iterar 3 (81*t+64)+1=2^d*(144*v) := by
    have s : 2^d*(128*v)=8*(2^d*(16*v)) := by
      rw [Nat.mul_left_comm 8, ← Nat.mul_assoc 8]
    have z : 2^d*(144*v)=9*(2^d*(16*v)) := by
      rw [Nat.mul_left_comm 9, ← Nat.mul_assoc 9]
    simp only [iterar]
    rw [paso (x:=81*t+64) (4*(2^d*(144*v))-4) (by omega),
        paso (x:=4*(2^d*(144*v))-4) (2*(2^d*(144*v))-2) (by omega),
        paso (2^d*(144*v)-1) (by omega)]
    omega
  have p := Triangulo.racha d _ _ y
  rw [Nat.mul_left_comm] at p
  rw [sumar d 2,show d+5=3+(d+2) by omega,sumar 3, sumar d 2,
      show iterar d (9*t+7)=128*(3^d*v)-1 by omega,
      show iterar d (iterar 3 (81*t+64))=144*(3^d*v)-1 by omega]
  exact ⟨a.trans b.symm,c.trans f.symm,g.trans j.symm⟩

theorem consultas {t d m : Nat} (h : Ruta t d m) :
    (Par (K m) → Par (L m) → Par t) ∧ (Par t → Par (L m) → Par (K m)) ∧
    (Par t → Par (K m) → Par (L m)) := by
  obtain ⟨p,q,r⟩ := sitios h
  have a : Junta (9*t+7) (9*K m+7) := ⟨_,_,p⟩
  have b : Junta (81*t+64) (9*L m+7) := ⟨_,_,q⟩
  have c : Junta (81*K m+64) (81*L m+64) := ⟨_,_,r⟩
  exact ⟨fun k l => trans a (trans k (trans c (trans (vuelta l) (vuelta b)))),
    fun t l => trans (vuelta a) (trans t (trans b (trans l (vuelta c)))),
    fun t k => trans (vuelta b) (trans (vuelta t) (trans a (trans k c)))⟩

theorem separacion {t d m : Nat} (x : Nat) (h : Ruta t d m) :
    Borde x t ↔ ¬(Borde x (K m) ↔ Borde x (L m)) := by
  obtain ⟨p,q,r⟩ := sitios h
  have cambia : ∀ {a b}, Junta a b → (Junta x a ↔ Junta x b) :=
    fun g => ⟨fun u => trans u g, fun u => trans u (vuelta g)⟩
  unfold Borde
  rw [cambia ⟨_,_,p⟩,cambia ⟨_,_,q⟩,cambia ⟨_,_,r⟩]
  by_cases a : Junta x (9*K m+7) <;> by_cases b : Junta x (9*L m+7) <;>
    by_cases c : Junta x (81*L m+64) <;> simp [a,b,c]

#print axioms tres
#print axioms sitios
#print axioms consultas
#print axioms separacion

/- Se puede recuperar cada origen de la ruta sin conocer su otro índice. -/
theorem unidad {t d v : Nat} (e : 9*t+8=2^d*(128*v)) : ¬3 ∣ v := by
  rintro ⟨w,rfl⟩
  rw [Nat.mul_left_comm 128, Nat.mul_left_comm (2^d)] at e
  omega

theorem descomponer {v w d c : Nat} (a : ¬3 ∣ v) (b : ¬3 ∣ w)
    (e : 3^d*v=3^c*w) : d=c ∧ v=w := by
  induction d generalizing c with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at e
    cases c with
    | zero => simp_all
    | succ c => rw [Nat.pow_succ',Nat.mul_assoc] at e; omega
  | succ d ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    cases c with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at e; omega
    | succ c =>
      rw [Nat.pow_succ',Nat.mul_assoc] at e
      have := ih (c:=c) (by omega)
      omega

def Conservado (t : Nat) := ¬36 ∣ t ∧ t%128≠56 ∧ t%8192≠3842

theorem aislados {t d m : Nat} (h : Ruta t d m) :
    0<m ∧ t<K m ∧ K m<L m ∧
    ∀ i, i=K m ∨ i=L m → Conservado i ∧ i%64≠2 ∧ ¬18 ∣ i := by
  obtain ⟨v,e,rfl⟩ := h
  have hv := unidad e
  have p : 0<3^d*v := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hq := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) d)
  rw [Nat.mul_left_comm] at e
  unfold K L Conservado
  refine ⟨p,by omega,by omega,?_⟩
  intro i hi
  omega

theorem disjuntos {t s d c m n i : Nat} (a : Ruta t d m) (b : Ruta s c n)
    (h : i=K m ∨ i=L m) (g : i=K n ∨ i=L n) : t=s ∧ d=c := by
  have p := (aislados a).1
  have q := (aislados b).1
  have em : m=n := by unfold K L at h g; omega
  obtain ⟨v,e,rfl⟩ := a
  obtain ⟨w,f,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := descomponer (unidad e) (unidad f) em
  omega

/- Tres tipos de índices omitidos. En el último caso se usa F. -/
inductive Destino : Nat → Nat → Prop where
  | uno (v i : Nat) (hi : i=576*v+255 ∨ i=3456*v+1534) : Destino (128*v+56) i
  | dos (v i : Nat) (hi : i=15552*v+7295 ∨ i=93312*v+43774) : Destino (8192*v+3842) i
  | tres (v : Nat) (hv : (36*v)%128≠56) : Destino (36*v) (128*v+2)

theorem escalaDestino {t i : Nat} (g : Destino t i) :
    Conservado i ∧ 24*t+19<24*i+19 ∧ 24*i+19<32*(24*t+19) := by
  unfold Conservado
  cases g <;> omega

theorem unico {t s i : Nat} (a : Destino t i) (b : Destino s i) : t=s := by
  have aux : ∀ {a b i j}, Destino a i → Destino b j → i=j → a=b := by
    intro a b i j p q e
    cases p <;> cases q <;> omega
  exact aux a b rfl

theorem salir {x t : Nat} (g : Borde x t) (o : ¬Conservado t) :
    ∃ i, Destino t i ∧ Borde x i := by
  by_cases a : t%128=56
  · let v := t/128
    have e : t=128*v+56 := by unfold v; omega
    have r : Ruta t 0 (9*v+4) := ⟨9*v+4,by simp only [Nat.pow_zero,Nat.one_mul]; omega,by simp⟩
    have p := (separacion x r).mp g
    rw [e]
    by_cases u : Borde x (K (9*v+4))
    · exact ⟨_,.uno v _ (by unfold K; omega),u⟩
    · exact ⟨L (9*v+4),.uno v _ (by unfold L; omega),by
        apply Classical.byContradiction
        intro l
        exact p (iff_of_false u l)⟩
  by_cases b : t%8192=3842
  · let v := t/8192
    have e : t=8192*v+3842 := by unfold v; omega
    have z := (conserva x (128*v+60)).mpr (by rw [← show t=64*(128*v+60)+2 by omega]; exact g)
    have r : Ruta (18*(128*v+60)) 1 (243*v+114) :=
      ⟨81*v+38,by rw [Nat.pow_one]; omega, by rw [Nat.pow_one]; omega⟩
    have p := (separacion x r).mp z
    rw [e]
    by_cases u : Borde x (K (243*v+114))
    · exact ⟨_,.dos v _ (by unfold K; omega),u⟩
    · exact ⟨L (243*v+114),.dos v _ (by unfold L; omega),by
        apply Classical.byContradiction
        intro l
        exact p (iff_of_false u l)⟩
  unfold Conservado at o
  obtain ⟨v,rfl⟩ := (show 36 ∣ t by omega)
  have p := (conserva x (2*v)).mp (by rw [show 18*(2*v)=36*v by omega]; exact g)
  rw [show 64*(2*v)+2=128*v+2 by omega] at p
  exact ⟨_,.tres v a,p⟩

#print axioms disjuntos
#print axioms aislados
#print axioms salir
#print axioms unico
#print axioms escalaDestino

theorem equivalencia : UnaClase.Todas ↔ ∀ t, Conservado t → Par t := by
  refine ⟨fun h t _ => fila.mp h t,?_⟩
  intro h
  apply fila.mpr
  intro t
  by_cases ht : Conservado t
  · exact h _ ht
  apply Classical.byContradiction
  intro p
  have g : Borde (9*t+7) t := fun e => p (e.mp ⟨0,0,rfl⟩)
  obtain ⟨i,di,gi⟩ := salir g ht
  have r := h i (escalaDestino di).1
  exact gi ⟨fun u => trans u r,fun u => trans u (vuelta r)⟩

/- Un código par identifica el propio índice. Uno impar marca una sola
   preimagen omitida. La separación decide qué destino usar. -/
def Codigo (t k : Nat) : Prop := k=2*t ∨ ∃ i, k=2*i+1 ∧ Destino t i

theorem cuenta {b l : List Nat} (hb : b.Nodup) (h : ∀ t ∈ b, ∃ k ∈ l, Codigo t k) :
    b.length ≤ l.length := by
  induction b generalizing l with
  | nil => simp
  | cons a b ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp hb
    obtain ⟨k,hk,ck⟩ := h a (by simp)
    have sub : ∀ t ∈ b, ∃ j ∈ l.erase k, Codigo t j := by
      intro t ht
      obtain ⟨j,hj,cj⟩ := h t (by simp [ht])
      have e : j≠k := by
        intro eq
        apply ha
        have same : a=t := by
          rcases ck with h1|⟨i,h1,p⟩ <;> rcases cj with h2|⟨s,h2,q⟩
          · omega
          · omega
          · omega
          · rw [show s=i by omega] at q
            exact unico p q
        rwa [same]
      exact ⟨j,(List.mem_erase_of_ne e).mpr hj,cj⟩
    have z := ih hu sub
    have pos : l.length ≠ 0 := by intro v; simp [List.length_eq_zero_iff.mp v] at hk
    rw [List.length_erase_of_mem hk] at z
    rw [List.length_cons]
    omega

def CubreFila (x X : Nat) (l : List Nat) :=
  ∀ t, Borde x t → X≤24*t+19 → 24*t+19<32*X → Conservado t → t ∈ l

theorem bloques {x X : Nat} {b d e : List Nat} (hb : b.Nodup)
    (h : ∀ t ∈ b, Borde x t ∧ X≤24*t+19 ∧ 24*t+19<32*X)
    (hd : CubreFila x X d) (he : CubreFila x (32*X) e) :
    b.length ≤ 2*d.length + e.length := by
  let l := (d.map (fun t => 2*t)) ++ (d++e).map (fun t => 2*t+1)
  have p : b.length ≤ l.length := by
    apply cuenta hb
    intro t ht
    obtain ⟨g,lo,hi⟩ := h t ht
    by_cases a : Conservado t
    · exact ⟨2*t,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,hd _ g lo hi a,rfl⟩)),.inl rfl⟩
    obtain ⟨i,di,gi⟩ := salir g a
    obtain ⟨u,v,w⟩ := escalaDestino di
    have im : i ∈ d++e := by
      rw [List.mem_append]
      by_cases c : 24*i+19<32*X
      · exact Or.inl (hd i gi (by omega) c u)
      · exact Or.inr (he i gi (by omega) (by omega) u)
    exact ⟨2*i+1,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,im,rfl⟩)),.inr ⟨i,rfl,di⟩⟩
  simp only [l,List.length_append,List.length_map] at p
  omega

#print axioms equivalencia
#print axioms bloques
end CruceSiete
