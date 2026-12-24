import Grid33
import Pts33
open Finset
namespace P33
namespace Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192
/-- Perfect hash for the 432 enumerated masks. The checker only needs
    correctness, not uniqueness or any properties of the hash. -/
def idx33 (b : ℕ) : ℕ :=
  let u := (407546154648806985955585605265371927350515137602911449592381833349362664187444074428615318202443748647748378220412355239799786064870967141366296551228272540819008820710277266467823415567624509893552275146273664470726617972475388653222225299500254501033842633377708313751286409836432099905801653559020704089265592267241723645670060955892965981804490860562421713120474161247030937436898749087218150480762009636656775736840334576688370892697697083281962304238930801888061969091448326618260548720117698562668875837657705701793766201180107845394592557675100174533109040510455317534903375504637827198028664236939044155969905900459834162458269677210345985159441440410287407629814134467878694857038045002646741663765139544056922776066204527837034370816423373909215015395585787713435484122001652431120184455475597969349862170532546879145975200230022740542342366213113143415436157804147429251600700001315529253295220224488936804779304679195541521664422642429602292666969178167127502299260757523105711221707588302905434367076549574290903359656422239546356229898837454132814682667784086689362529491237522550645726269016395642371953555315434989295624639955725498786359937340620457585613249623990840999216481621723142661427425495996635365519674209274241194645137921969754715196038912348943627718867344611712724926238272140622208933666569623347851562393807455822687328147764476546417996857856 / 2^(9*(b%509))) % 512
  (4641388153130038856435496993148639868958102343085211232711179899187043348920328247495736694901616040027260796429446925930043826829443248427141274601647123056182110820218285053649372371960764719456515292065499835446628060095159743414117900886201613681070986806298133219614676397878801074570484506788830051178333200300801579574240304126521955208553548814636450169892834858823879744902431425734591061508770065337824801693628684118662697962685398742606460565759586644368503461360994025161292573281414520073345089714734364920520850482561066564268363987112775975348685083571070354602615010085338175436929477200747298828813897096243051587830355704274888224505821139726221100988416697231807410480399125037569948977349522413328592354480779521938999935530205415869782751953031165751474347391153047834456245149292888489187356887555782187229650892529094299526655890908504777312254643104557153398558313468237332372380081288945935007001965749573072275496454593848025233519993316879107094024151168688801271874533350568217808192864096144773695624512817553277617192360706306065915594356434467946400661166632515893738738135396038612801363816557979085476956903836959461243439429782708880875341400672024622090392849685464280260271342212130206496211937577764924836684974537304805989851937275166777003777410946779518097882040875480030941866540060914120475732445694791138902188399132587128617485666686481216839629239694781574323378300 / 2^(9*((b+u)%521))) % 512

/-- Enumerate in increasing order, retaining only cells with distinct
    row and column, and check each leaf mask against the supplied table. -/
def check33 : ℕ → List (Fin 26) → ℕ → Bool
  | 0, _, b =>
    let i := idx33 b
    i < 432 && bits i == b && (b.testBit 0 || b.testBit 25 || i < 96)
  | n+1, ys, b => ys.all fun x =>
    check33 n (ys.filter fun y => x < y && gx x != gx y && gy x != gy y) (b ||| 2^x.val)

private theorem checked33 : check33 5 (List.finRange 26) 0 = true := by decide +kernel

private def separated (s : Finset (Fin 26)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → gx x ≠ gx y ∧ gy x ≠ gy y

private theorem run33 (n : ℕ) (s : Finset (Fin 26)) (ys : List (Fin 26)) (b : ℕ)
    (h : check33 n ys b = true) (hs : separated s) (hc : s.card = n) (hy : ∀ x ∈ s, x ∈ ys) :
    ∃ i : ℕ, i < 432 ∧ (∀ x : Fin 26, x ∈ pts i ↔ x ∈ s ∨ b.testBit x.val = true) ∧
      (0 ∉ pts i → 25 ∉ pts i → i < 96) := by
  induction n generalizing s ys b with
  | zero =>
    rw [card_eq_zero] at hc
    subst s
    simp only [check33, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hb⟩, ho⟩ := h
    refine ⟨idx33 b, hi, ?_, ?_⟩
    · simp [pts, hb]
    · simp [pts, hb]
      simp at ho; grind
  | succ n ih =>
    obtain ⟨x, hx, hl⟩ := exists_min_image s id (card_pos.mp (by omega))
    rw [check33, List.all_eq_true] at h
    have h' := h x (hy x hx)
    have ih' := ih (s.erase x) _ _ h'
      (fun a ha b hb => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (by rw [card_erase_of_mem hx]; omega)
    obtain ⟨i, hi, hmem, hf⟩ := ih' (by
      intro y hy'
      obtain ⟨hne, hys⟩ := mem_erase.mp hy'
      obtain ⟨h1, h2⟩ := hs x hx y hys (Ne.symm hne)
      have h3 : x < y := lt_of_le_of_ne (hl y hys) (Ne.symm hne)
      simp [hy y hys, h1, h2, h3])
    refine ⟨i, hi, ?_, hf⟩
    intro y
    rw [hmem, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [mem_erase, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj]
    by_cases hxy : x = y
    · subst y; simp [hx]
    · simp [hxy, Ne.symm hxy]

private theorem index33 (s : Finset (Fin 26)) (hs : separated s) (hc : s.card = 5) :
    ∃ i : ℕ, i < 432 ∧ pts i = s ∧ (0 ∉ s → 25 ∉ s → i < 96) := by
  obtain ⟨i, hi, hm, ho⟩ := run33 5 s _ _ checked33 hs hc (fun x _ => List.mem_finRange x)
  have e : pts i = s := by ext x; simp [hm]
  exact ⟨i, hi, e, by rwa [← e]⟩
/-- One change of coordinates for each of the 96 flagless words,
    encoded as 25 five-bit values (the flags are fixed). -/
private def mover (i : ℕ) (x : Fin 26) : Fin 26 :=
  if x = 0 ∨ x = 25 then x else ⟨( 447890856581729856707482689520890664247748962661538158960481121446303285237165345663851792270641488143883223431710801365584598105414493328056572425057703607934038681265779951602240895965007751329437360291387643655817551295324031393445635969734026021806213876323583895388269385747937774656787578877374449472911857427541689134828585182894704840053296267486719583990780197200872497752339860366249516549920339736053365691775613645213439374683011094696663062164002308201757779298499664626955204353296057199140435408630474304231918226692563901726905659385391674651187713768694929509948082428251166555573605931830597977173990241695848577934552821392031120152869535871031592706578868720941067233723012285428924716003655887732136315584037525176753725795873443527766131237742034753772747086767837006869293210834177240048024247581129170211271168703567046081031030439640116125569066021067925531490422686083557456811446679225790011940901768461856481536283062674794945625982250746451923773522415089854322449583758374550886252371552462625541973213772113897677558160228862742654691981201470620339640608860633056176039120524127064727730284329620992099329115655594055258629859490537324281978897600653593758551192458450974818770973191225680541383424202974856523511294278423491995347336804001615555003269205172935222293250453086174267408056534582757814914746395332304822375064750073143484312893012504415375250941365601523997333665418881419125786417109079251345878835935288646113591295368983256747622976299888709046008084499590792359903659893939703503581278415007320225952781839690990790711232404972495162049053638779074993031139153386313646126779191007337872844981586436130737406771061164933718429809706826966671579773746138675627740161030059056660839233846249566952686576281146332182476063868825681033528545248151765625058732327374268693028027840591289092183743923684645704126080009257417661911849762998264826766961550109406494271305739704305117829197488874495409481280555547891268399695995163021043568903918862822337134942548236882079329322366229466154921839380695620164414946505471043109086497430280130501700346554350199736439413336076672675514884485178899472306582662725893098610103554086773513310838315308440770861269362841554203004398401741669291951925302462705410434602479814765021947804039827895961352578171139662887928864369578593181537399068628127695923405914899733972849562626736595056269993607555465894845379538325245193353482207635427999593386518755968248873832585584355881085474625935897929340043568689665495855472394885361945141219393334027299082850320007719417576946234154742366758588961212888776192108686357818776609222565300965480913057656334428436650782267995591359526721893962272055784353358412151510419701103210860688921721700491724732577561414646660252817214497846300781642423279956833414096525376884791089452814760024364096216150225557855143616570123545354273729594654122764152275084852957845325347620811733699776298560329647077931805919269704710849448147261791323192465399930878895852593305891985805349784235158477235719767140686537260947204302614854069380053314709461731434554398367661185635549309511267830718794659844172475781097682985115201192848397268862445928051453294534689270618508335512294471443174539454390545428836017062948321632558668674044118663543244989128156632908624434722553058775967881565070281354009275154262719083441896559309652113627564568182484576976597878909304262789517918658314037276881450055931591962806180425110726488980408683876281928855957690701545565450893819820038969979559812821747784033943351049838658794521543800185131475154220962232465019267974769646569525246278547617712160 / 2^(125*i+5*x.val) % 32) % 26, Nat.mod_lt _ (by decide)⟩

private theorem moveOK : ∀ i : Fin 96, ∀ x : Fin 26,
    (x ∈ pts i.val → mover i.val x ∈ pts 0) ∧ ∀ y : Fin 26,
      (x ≠ y → mover i.val x ≠ mover i.val y) ∧
      (gx x ≠ gx y → gx (mover i.val x) ≠ gx (mover i.val y)) ∧
      (gy x ≠ gy y → gy (mover i.val x) ≠ gy (mover i.val y)) := by decide +kernel

variable (P : Grid)

private theorem sep {i} (hi : i ∈ P.S) : separated (P.p i) := by
  intro x hx y hy hxy
  constructor
  · intro h
    by_cases h5 : gx x = 5
    · exact hxy ((show ∀ a b, gx a = 5 → gx b = 5 → a = b by decide +kernel) x y h5 (h ▸ h5))
    · exact hxy (P.hor i hi x y hx hy h h5)
  · intro h
    by_cases h5 : gy x = 5
    · exact hxy ((show ∀ a b, gy a = 5 → gy b = 5 → a = b by decide +kernel) x y h5 (h ▸ h5))
    · exact hxy (P.ver i hi x y hx hy h h5)

private def grp (k : Fin 4) := P.S.filter fun i => P.g i = k

private theorem order : ∃ a b c d : Fin 4,
    (P.grp b).card ≤ (P.grp a).card ∧ (P.grp c).card ≤ (P.grp b).card ∧
    (P.grp d).card ≤ (P.grp c).card ∧
    P.S = P.grp a ∪ P.grp b ∪ P.grp c ∪ P.grp d ∧
    P.S.card = (P.grp a).card + (P.grp b).card + (P.grp c).card + (P.grp d).card := by
  let f := fun k => (P.grp k).card
  let e := Tuple.sort f
  have h : Monotone (f ∘ e) := Tuple.monotone_sort f
  refine ⟨e 3, e 2, e 1, e 0, h (show (2 : Fin 4) ≤ 3 by decide),
    h (show (1 : Fin 4) ≤ 2 by decide), h (show (0 : Fin 4) ≤ 1 by decide), ?_, ?_⟩
  · ext x
    have he : ∀ i : Fin 4, i = e 0 ∨ i = e 1 ∨ i = e 2 ∨ i = e 3 := by
      intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      fin_cases j <;> simp
    specialize he (P.g x)
    simp only [grp, mem_union, mem_filter]
    tauto
  · have h0 : P.S.card = ∑ i, f i := card_eq_sum_card_fiberwise (f := P.g) (fun _ _ => mem_univ _)
    rw [h0, ← Equiv.sum_comp e f, Fin.sum_univ_four]
    dsimp [f]
    omega

private theorem free (a : Fin 4) (ha : 4 ≤ (P.grp a).card) :
    ∃ i ∈ P.grp a, ∃ j ∈ P.grp a, i ≠ j ∧
      0 ∉ P.p i ∧ 25 ∉ P.p i ∧ 0 ∉ P.p j ∧ 25 ∉ P.p j := by
  have small (x : Fin 26) : ((P.grp a).filter fun i => x ∈ P.p i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨⟨hi, hai⟩, hxi⟩ := (show (i ∈ P.S ∧ P.g i = a) ∧ x ∈ P.p i by simpa [grp] using hi)
    obtain ⟨⟨hj, haj⟩, hxj⟩ := (show (j ∈ P.S ∧ P.g j = a) ∧ x ∈ P.p j by simpa [grp] using hj)
    by_contra ne
    exact disjoint_left.mp (P.same i hi j hj ne (hai.trans haj.symm)) hxi hxj
  let s := P.grp a
  let t := s.filter fun i => 0 ∉ P.p i
  have ht : 3 ≤ t.card := by
    have h := @card_filter_add_card_filter_not _ s (fun i => 0 ∈ P.p i) _ _
    have h' := small 0
    dsimp [t,s] at *; omega
  have hu : 1 < (t.filter fun i => 25 ∉ P.p i).card := by
    have h := @card_filter_add_card_filter_not _ t (fun i => 25 ∈ P.p i) _ _
    have h' := (card_le_card (filter_subset_filter (fun i => 25 ∈ P.p i) (show t ⊆ s from filter_subset _ _))).trans (small 25)
    omega
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp hu
  simp only [t, s, mem_filter] at hi hj
  exact ⟨i, hi.1.1, j, hj.1.1, ne, hi.1.2, hi.2, hj.1.2, hj.2⟩

private theorem indexMany (r : Fin 33) (hr : r ∈ P.S) (h0 : 0 ∉ P.p r) (h25 : 25 ∉ P.p r) :
    ∃ f : Fin 33 → ℕ, f r = 0 ∧ Set.InjOn f ↑P.S ∧
      (∀ i ∈ P.S, f i < 432 ∧ (0 ∉ P.p i → 25 ∉ P.p i → f i < 96) ∧
        flags (f i) = (P.p i ∩ {0,25}).card) ∧
      (∀ i ∈ P.S, ∀ j ∈ P.S, (pts (f i) ∩ pts (f j)).card = (P.p i ∩ P.p j).card) := by
  obtain ⟨a, -, he, h⟩ := index33 _ (P.sep hr) (P.card _ hr)
  have ho := moveOK ⟨a, h h0 h25⟩
  let m := mover a
  have inj : Function.Injective m := by
    intro x y eq
    by_contra hx
    exact (ho x).2 y |>.1 hx eq
  have mz : m 0 = 0 := by simp [m, mover]
  have mw : m 25 = 25 := by simp [m, mover]
  have hl : ∀ i, ∃ j, i ∈ P.S → (i = r → j = 0) ∧ j < 432 ∧ pts j = (P.p i).image m ∧
      (0 ∉ P.p i → 25 ∉ P.p i → j < 96) := by
    intro i
    by_cases hi : i ∈ P.S
    · have hc : ((P.p i).image m).card = 5 := by rw [card_image_of_injective _ inj, P.card i hi]
      by_cases hir : i = r
      · subst i
        refine ⟨0, fun _ => ⟨fun _ => rfl, by decide, Eq.symm (eq_of_subset_of_card_le ?_ ?_), fun _ _ => by decide⟩⟩
        · rw [← he]
          exact image_subset_iff.mpr fun x hx => (ho x).1 hx
        · rw [hc]; decide +kernel
      · have hs : separated ((P.p i).image m) := by
          intro u hu v hv hne
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
          obtain ⟨h1,h2⟩ := P.sep hi x hx y hy (fun e => hne (congrArg m e))
          exact ⟨((ho x).2 y).2.1 h1, ((ho x).2 y).2.2 h2⟩
        obtain ⟨j, hj, heq, hp⟩ := index33 _ hs hc
        refine ⟨j, fun _ => ⟨fun e => False.elim (hir e), hj, heq, fun hz hw => hp ?_ ?_⟩⟩
        · intro hh
          obtain ⟨x,hx,e⟩ := mem_image.mp hh
          exact hz ((inj (e.trans mz.symm)) ▸ hx)
        · intro hh
          obtain ⟨x,hx,e⟩ := mem_image.mp hh
          exact hw ((inj (e.trans mw.symm)) ▸ hx)
    · exact ⟨0, fun h' => False.elim (hi h')⟩
  choose f hf using hl
  have hpair (i) (hi : i ∈ P.S) (j) (hj : j ∈ P.S) :
      (pts (f i) ∩ pts (f j)).card = (P.p i ∩ P.p j).card := by
    rw [(hf i hi).2.2.1, (hf j hj).2.2.1, ← image_inter _ _ inj, card_image_of_injective _ inj]
  refine ⟨f, (hf _ hr).1 rfl, ?_, ?_, hpair⟩
  · intro i hi j hj eq
    by_contra hne
    have h1 := P.lin i hi j hj hne
    rw [← hpair i hi j hj, eq, hpair j hj j hj, inter_self, P.card j hj] at h1
    omega
  · intro i hi
    refine ⟨(hf i hi).2.1, (hf i hi).2.2.2, ?_⟩
    have hcard (s : Finset (Fin 26)) : flagCount s = (s ∩ {0,25}).card := by
      by_cases hz : 0 ∈ s <;> by_cases hw : 25 ∈ s <;>
        simp [inter_comm s, insert_inter_of_mem, insert_inter_of_notMem, flagCount, hz, hw]
    have hiw : image m ({0,25} : Finset (Fin 26)) = {0,25} := by simp [mz, mw]
    rw [flags, hcard, (hf i hi).2.2.1, ← hiw, ← image_inter _ _ inj, card_image_of_injective _ inj, hiw]

include P in
theorem nest : ∃ A B C D, Nested33 A B C D := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hu, hs⟩ := P.order
  have ht := P.size
  have ha : 4 ≤ (P.grp a).card := by omega
  obtain ⟨i, hi, j, hj, hne, hi0, hi25, hj0, hj25⟩ := P.free a ha
  have hi' := (mem_filter.mp hi).1
  have hj' := (mem_filter.mp hj).1
  obtain ⟨f, hf0, inj, hf, hp⟩ := P.indexMany i hi' hi0 hi25
  let G := fun k => (P.grp k).image f
  have gc (k) : (G k).card = (P.grp k).card :=
    card_image_of_injOn (inj.mono (fun _ h => (mem_filter.mp h).1))
  have eq : G a ∪ G b ∪ G c ∪ G d = P.S.image f := by
    dsimp [G]
    rw [← image_union, ← image_union, ← image_union, ← hu]
  have mem (g : Finset ℕ) (hg : g ∈ [G a, G b, G c, G d]) : ∃ k, g = G k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with e|e|e|e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have dis (x) (hx : x ∈ P.S) (y) (hy : y ∈ P.S) : Disjoint (pts (f x)) (pts (f y)) ↔ Disjoint (P.p x) (P.p y) := by
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, hp x hx y hy, card_eq_zero]
  refine ⟨G a, G b, G c, G d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gc]; exact P.sizeG _
  · rwa [gc, gc]
  · rwa [gc, gc]
  · rwa [gc, gc]
  · rwa [gc, gc, gc, gc, ← hs]
  · rw [eq]
    exact image_subset_iff.mpr fun x hx => mem_range.mpr (hf x hx).1
  · exact hf0 ▸ mem_image_of_mem f hi
  · exact ⟨f j, mem_image_of_mem f hj, fun e => hne (inj hi' hj' (hf0.trans e.symm)), (hf j hj').2.1 hj0 hj25⟩
  · rw [eq, card_image_of_injOn inj, gc, gc, gc, gc, hs]
  · rw [eq]
    intro u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    rw [hp x hx y hy]
    exact P.lin x hx y hy (fun e => hne (congrArg f e))
  · intro g hg u hu v hv hne
    obtain ⟨k, rfl⟩ := mem g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨hx, h1⟩ := mem_filter.mp hx
    obtain ⟨hy, h2⟩ := mem_filter.mp hy
    exact (dis x hx y hy).mpr (P.same x hx y hy (fun e => hne (congrArg f e)) (h1.trans h2.symm))
  · rw [eq]
    intro g hg u hu
    obtain ⟨k, rfl⟩ := mem g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx, hk⟩ := mem_filter.mp hx
    rw [(hf x hx).2.2, add_comm]
    refine le_trans (Nat.add_le_add_right ?_ _) (P.gap x hx)
    refine le_trans (card_le_card ?_) (card_image_le (f := f))
    intro v hv
    obtain ⟨hv, hvd⟩ := mem_filter.mp hv
    obtain ⟨hv, hvg⟩ := mem_sdiff.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_, (dis x hx y hy).mp hvd⟩, rfl⟩
    intro e
    exact hvg (mem_image_of_mem f (mem_filter.mpr ⟨hy, e.trans hk⟩))
end Grid
end P33
#print axioms P33.Grid.nest
