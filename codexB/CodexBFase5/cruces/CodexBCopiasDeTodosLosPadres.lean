import CodexBCincoFechasDeAjuste

/- Codex B · Igualdad entre mapas de subfamilias de todos los padres.
   Un mismo punto de destino, una fecha y un peso independientemente
   de la etiqueta del padre y de los bits y tritos ya fijados. -/
namespace CodexBCopiasDeTodosLosPadres
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCopiaSimultanea (D A Q alza copia apto sincroniza dentro)
open CodexBCincoFechasDeAjuste
open CodexBVentanaTernaria (largo)
open CodexBCartografia
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a e b h j P L w v : ℕ} {u : Coordenadas}
set_option maxHeartbeats 1500000

def lista (a b h j P L : ℕ) :=
  viajero a ∧ reducido a b h ∧ D b≤P ∧ P≤11+j ∧ largo (P+(h+2))≤L

noncomputable def base (a b h j P : ℕ) :=
  open Classical in if t : ∃ n, ajuste a b h j P n then t.choose else 0
noncomputable def nuevo (a b h j P : ℕ) :=
  alza a b h (base a b h j P)
noncomputable def replica (a b h j P L w : ℕ) :=
  copia (nuevo a b h j P) (b+j) h L w

theorem fija (r : lista a b h j P L) :
    viajero (nuevo a b h j P) ∧ apto (nuevo a b h j P) (b+j) h L ∧
    peso (D (b+j)) (nuevo a b h j P)=P := by
  obtain ⟨p,q,f,g,l⟩ := r
  have e := prepara p h f g
  have t : ajuste a b h j P (base a b h j P) := by
    unfold base;rw [dite_eq_left e];exact e.choose_spec
  obtain ⟨y,z⟩ := baja p q t.1
  refine ⟨y,CodexBCopiaSimultanea.reducido z ?_,t.2⟩
  rw [Q,nuevo,t.2]
  exact l

theorem todos (r : lista a b h j P L) (p : viajero w) :
    replica a b h j P L w∈clase a b h ∧ viajero (replica a b h j P L w) ∧
    iterar (D (b+j)+L) (replica a b h j P L w)=T w ∧
    peso (D (b+j)+L) (replica a b h j P L w)=P+1 := by
  obtain ⟨y,z,f⟩ := fija r
  obtain ⟨g,t⟩ := sincroniza z p
  rw [f] at t
  obtain ⟨⟨n,m⟩,e⟩ := dentro y (b+j) h L w
  refine ⟨⟨base a b h j P+2^j*n,?_⟩,e,g,t⟩
  unfold replica
  rw [m,pow_add]
  unfold nuevo alza
  ring

theorem cruzada (r : lista a b h j P L) (s : lista e b h j P L)
    (p : viajero w) (q : viajero v) :
    mapa (ventana 45) (replica a b h j P L w) (replica e b h j P L v) u ↔
    mapa (ventana 45) w v u := by
  obtain ⟨_,t,f⟩ := todos r p
  obtain ⟨_,y,g⟩ := todos s q
  rw [CodexBCoordenadasEn45.completa t y le_rfl,
      CodexBCoordenadasEn45.completa p q le_rfl,
      CodexBCuartoPiso.cola f g,
      CodexBCuartoPiso.cola (CodexBCuartoPiso.uno p) (CodexBCuartoPiso.uno q)]

theorem mismo (r : lista a b h j P L) (s : lista e b h j P L)
    (p : viajero w) :
    anota (replica a b h j P L w) (D (b+j)+L)
      (replica e b h j P L w) (D (b+j)+L) 0 := by
  obtain ⟨_,_,f,g⟩ := todos r p
  obtain ⟨_,_,k,n⟩ := todos s p
  exact ⟨f.trans k.symm,by unfold marca;rw [g,n,sub_self]⟩

theorem orden (r : lista a b h j P L) (p : viajero w) (q : viajero v)
    (l : w<v) : replica a b h j P L w<replica a b h j P L v :=
  CodexBCopiasSeparadas.orden (fija r).2.1 p q l

theorem padre (p : viajero a) (t : a<589824) (l : 774840978≤L) :
    lista a 0 0 5 16 L := ⟨p,by simpa [reducido] using t,by decide,by decide,l⟩

theorem simultanea (l : 774840978≤L) :
    ∃ R : ℕ → ℕ → ℕ, ∀ a, viajero a → a<589824 → ∀ w, viajero w →
      R a w%589824=a ∧ iterar (21+L) (R a w)=T w ∧ peso (21+L) (R a w)=17 := by
  refine ⟨fun a w=>replica a 0 0 5 16 L w,?_⟩
  intro a p t w q
  obtain ⟨⟨n,h⟩,_,g,k⟩ := todos (padre p t l) q
  exact ⟨by change replica a 0 0 5 16 L w%589824=a;rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t],g,k⟩

end CodexBCopiasDeTodosLosPadres
#print axioms CodexBCopiasDeTodosLosPadres.fija
#print axioms CodexBCopiasDeTodosLosPadres.todos
#print axioms CodexBCopiasDeTodosLosPadres.cruzada
#print axioms CodexBCopiasDeTodosLosPadres.mismo
#print axioms CodexBCopiasDeTodosLosPadres.orden
#print axioms CodexBCopiasDeTodosLosPadres.padre
#print axioms CodexBCopiasDeTodosLosPadres.simultanea
